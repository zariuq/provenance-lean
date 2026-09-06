import Mathlib.Data.Fin.VecNotation

import Provenance.AnnotatedDatabase
import Provenance.Query
import Provenance.QueryAnnotatedDatabase
import Provenance.Util.ValueType

def Query.rewriting [ValueType T] (q: Query T n) (hq: q.noAgg) : Query (T⊕K) (n+1) := match q with
| Rel   n  s  => Rel (n+1) s
| Proj  ts q  =>
  let ts :=
    (λ (k: Fin (n+1)) => if h : ↑k<n then (ts ⟨k,h⟩).castToAnnotatedTuple
                         else Term.index (Fin.last q.arity))
  Proj ts (q.rewriting (noAggProj hq rfl))
| Sel   φ  q  => Sel φ.castToAnnotatedTuple (q.rewriting (noAggSel hq rfl))
| @Prod T n₁ n₂ n hn q₁ q₂ =>
  let tmp :=
    @Query.Prod (T⊕K) (n₁+1) (n₂+1) (n+2) (by omega) (q₁.rewriting (noAggProd hq rfl).left)
  let product := tmp (q₂.rewriting (noAggProd hq rfl).right)
  let ts : Tuple (Term (T⊕K) (n+2)) (n+1) :=
    (λ k: Fin (n+1) =>
      if ↑k<n₁ then #(k.castLE (by simp))
    else if (↑k<n: Prop) then #(Fin.ofNat _ (↑k+1))
    else Term.mul #(Fin.ofNat _ n₁) #(Fin.ofNat _ (n+1)))
  Proj ts product
| Sum   q₁ q₂ => Sum (q₁.rewriting (noAggSum hq rfl).left) (rewriting q₂ (noAggSum hq rfl).right)
| Dedup q     =>
  let q' := q.rewriting (noAggDedup hq rfl)
  Agg (λ (k: Fin n) ↦ k.castLE (by simp)) ![#(Fin.last n)] ![AggFunc.sum] q'
| Diff  q₁ q₂ =>
  let q'₁ := q₁.rewriting (noAggDiff hq rfl).left
  let q'₂ := q₂.rewriting (noAggDiff hq rfl).right
  let joinCond₁ :=
    ((List.range n).map
      (λ k ↦ @DBFilter.BT (T⊕K) (2*n+1) (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k+n+1))))).foldr
      (λ t t' ↦ DBFilter.And t t') DBFilter.True
  let prod₁t := λ r ↦ Sel joinCond₁ (@Query.Prod _ (n+1) n (2*n+1) (by omega) q'₁ r)
  let prod₁r := Diff (Dedup (Proj (λ (k: Fin n) ↦ (Term.index (k.castLE (by simp)))) q'₁))
                     (Dedup (Proj (λ (k: Fin n) ↦ (Term.index (k.castLE (by simp)))) q'₂))
  let prod₁ := prod₁t (prod₁r)
  let joinCond₂ :=
    ((List.range n).map
      (λ k ↦ @DBFilter.BT (T⊕K) (2*n+2) (#(Fin.ofNat _ k)==#(Fin.ofNat _ (k+n+1))))).foldr
      (λ t t' ↦ DBFilter.And t t') DBFilter.True
  have h₂ : (2*n+2 - (n+1): ℕ) = n+1  := by omega
  let prod₂t := λ r ↦ Sel joinCond₂ (@Query.Prod _ (n+1) (n+1) (2*n+2) (by omega) q'₁ r)
  let prod₂r := Agg (λ (k: Fin n) ↦ (k.castLE (by simp))) ![#(Fin.last n)] ![AggFunc.sum] q'₂
  let prod₂ := prod₂t (prod₂r)
  let ts₁ := (λ (k: Fin (n+1)) ↦ #(k.castLE (by omega)))
  let ts₂ := (λ (k: Fin (n+1)) ↦ if ↑k<n then #(k.castLE (by omega))
                                 else Term.sub #(Fin.ofNat _ n) #(Fin.last (2*n+1)))
  Sum (Proj ts₁ prod₁) (Proj ts₂ prod₂)
| Agg _ _ _ _ => by simp[noAgg] at hq

lemma Query.rewriting_valid_prod_heqn (hn: n₁+n₂=n): n₁+1 + (n₂+1) = n+2 := by omega

lemma Query.rewriting_valid_prod0 [Mul K] {n₁ n₂ n: ℕ}
  (hn: n₁+n₂=n)
  (heq : (Fin (n₁ + n₂) → T) = (Fin n → T)):
  ∀ (ar₁: AnnotatedRelation T K n₁) (ar₂: AnnotatedRelation T K n₂), AnnotatedRelation.toComposite
  (Multiset.map (fun x ↦ (cast heq (Fin.append x.1.1 x.2.1), x.1.2 * x.2.2))
    (Multiset.product (ar₁) (ar₂))) = (
      AnnotatedRelation.toComposite
      (Multiset.map (fun x ↦ (Fin.append x.1.1 x.2.1, x.1.2 * x.2.2))
        (Multiset.product (ar₁) (ar₂)))).cast (by simp[hn]) := by
        intro ar₁ ar₂
        subst n
        rfl

lemma cast_apply
  (f: Tuple T n → α)
  (t: Tuple T m)
  (hn: n=m) :
    @cast (Tuple T n → α) (Tuple T m → α) (by simp[hn]) f t
  = f (t.cast (Eq.symm hn)) := by
    subst hn
    simp[Tuple.cast]

private def diffKeyProj {T K : Type} {n : ℕ} (t : Tuple (T ⊕ K) (n + 1)) :
    Tuple (T ⊕ K) n :=
  fun k => t (k.castLE (by simp))

private def diffProj1 {T K : Type} {n : ℕ} (t : Tuple (T ⊕ K) (2 * n + 1)) :
    Tuple (T ⊕ K) (n + 1) :=
  fun k => t (k.castLE (by omega))

private def diffProj2 {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (t : Tuple (T ⊕ K) (2 * n + 2)) : Tuple (T ⊕ K) (n + 1) :=
  fun k =>
    if hk : ↑k < n then
      t (k.castLE (by omega))
    else
      t (Fin.ofNat _ n) - t (Fin.last (2 * n + 1))

private lemma diffProj2_eq_expanded {T K : Type} [ValueType (T ⊕ K)] {n : ℕ} :
    (fun x : Tuple (T ⊕ K) (2 * n + 2) => diffProj2 (T := T) (K := K) (n := n) x) =
    (fun x => fun k : Fin (n + 1) =>
      (if (k : ℕ) < n then #(k.castLE (by omega))
        else Term.sub #(Fin.ofNat _ n) #(Fin.last (2 * n + 1))).eval x) := by
  funext x k
  by_cases hk : (k : ℕ) < n
  · simp [diffProj2, hk, Term.eval]
  · simp [diffProj2, hk, Term.eval]

private def diffJoin1Prop {T K : Type} {n : ℕ} (t : Tuple (T ⊕ K) (2 * n + 1)) : Prop :=
  ∀ k : Fin n, t (k.castLE (by omega)) = t (Fin.ofNat _ (k.1 + n + 1))

private def diffJoin2Prop {T K : Type} {n : ℕ} (t : Tuple (T ⊕ K) (2 * n + 2)) : Prop :=
  ∀ k : Fin n, t (k.castLE (by omega)) = t (Fin.ofNat _ (k.1 + n + 1))

private def keyEmbed {T K : Type} {n : ℕ} (u : Tuple T n) : Tuple (T ⊕ K) n :=
  fun k => Sum.inl (u k)

private noncomputable local instance diffJoin1PropDecidable {T K : Type} {n : ℕ} :
    DecidablePred (@diffJoin1Prop T K n) :=
  Classical.decPred _

private noncomputable local instance diffJoin2PropDecidable {T K : Type} {n : ℕ} :
    DecidablePred (@diffJoin2Prop T K n) :=
  Classical.decPred _

private local instance dbFilterEvalDecidable {T : Type} [ValueType T] {n : ℕ}
    (φ : DBFilter T n) : DecidablePred φ.eval :=
  φ.evalDecidable

-- Helper: folded conjunction of DBFilters evaluates iff all components do
private lemma dbfilter_foldr_and_true_eval_iff {T : Type} [ValueType T]
    (l : List (DBFilter T n)) (x : Tuple T n) :
    (l.foldr (fun t t' => DBFilter.And t t') DBFilter.True).eval x ↔ ∀ φ ∈ l, φ.eval x := by
  induction l with
  | nil => simp [DBFilter.eval]
  | cons φ l ih =>
    simp only [List.foldr_cons, DBFilter.eval, ih, List.mem_cons, forall_eq_or_imp]

-- Helper: keyEmbed is injective
private lemma keyEmbed_injective {T K : Type} [ValueType T] [ValueType (T ⊕ K)] :
    Function.Injective (keyEmbed (T := T) (K := K) (n := n)) := by
  intro u v huv
  funext k
  have := congrFun huv k
  simpa [keyEmbed] using this

-- Helper: Relation.cast preserves addition
private lemma relation_cast_add {T : Type} {n m : ℕ} (h : n = m) (r₁ r₂ : Relation T n) :
    Relation.cast h (r₁ + r₂) = Relation.cast h r₁ + Relation.cast h r₂ := by
  subst h; rfl

-- Helper: Relation.cast preserves zero
private lemma relation_cast_zero {T : Type} {n m : ℕ} (h : n = m) :
    Relation.cast h (0 : Relation T n) = (0 : Relation T m) := by
  subst h; rfl

-- Helper: the relation product (custom HMul) is zero on the left
private lemma relation_zero_mul {T : Type} [ValueType T] {n₁ n₂ : ℕ}
    (s : Relation T n₂) :
    (0 : Relation T n₁) * s = (0 : Relation T (n₁ + n₂)) := by
  show Multiset.map _ (Multiset.product (0 : Relation T n₁) s) = 0
  rw [show Multiset.product (0 : Relation T n₁) s = 0 from Multiset.zero_product _,
      Multiset.map_zero]

-- Helper: membership in dedup sub dedup
private lemma mem_dedup_sub_dedup {α : Type _} [DecidableEq α] (s₁ s₂ : Multiset α) (a : α) :
    a ∈ s₁.dedup - s₂.dedup ↔ a ∈ s₁ ∧ a ∉ s₂ := by
  rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_dedup, Multiset.count_dedup]
  constructor
  · intro h
    have h₁ : a ∈ s₁ := by by_contra hc; simp [hc] at h
    have h₂ : a ∉ s₂ := by intro hc; simp [hc, h₁] at h
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

-- Helper: nodup of dedup sub
private lemma nodup_dedup_sub {α : Type _} [DecidableEq α] (s₁ s₂ : Multiset α) :
    (s₁.dedup - s₂.dedup).Nodup :=
  Multiset.nodup_of_le (Multiset.sub_le_self _ _) (Multiset.nodup_dedup s₁)

-- Helper: Relation.cast distributes over map
private lemma relation_cast_map {T : Type} {n m : ℕ} (h : n = m) {α : Type _}
    (f : α → Tuple T n) (s : Multiset α) :
    Relation.cast h (Multiset.map f s) = Multiset.map (fun x => Tuple.cast h (f x)) s := by
  subst h; rfl

-- Helper: HMul cons decomposition for Relations (stated at Multiset level)
private lemma relation_mul_cons {T : Type} [ValueType T] {n₁ n₂ : ℕ}
    (s : Tuple T n₁) (S : Multiset (Tuple T n₁)) (D : Multiset (Tuple T n₂)) :
    Multiset.map (fun (p : Tuple T n₁ × Tuple T n₂) => Fin.append p.1 p.2)
      (Multiset.product (s ::ₘ S) D) =
    Multiset.map (Fin.append s) D +
    Multiset.map (fun (p : Tuple T n₁ × Tuple T n₂) => Fin.append p.1 p.2)
      (Multiset.product S D) := by
  simp only [Multiset.product, Multiset.cons_bind, Multiset.map_add, Multiset.map_map,
             Function.comp]
  rfl

-- Helper: filter (· = a) on nodup multiset gives singleton or empty
private lemma filter_eq_of_nodup {α : Type _} [DecidableEq α] {s : Multiset α}
    (hs : s.Nodup) (a : α) :
    s.filter (· = a) = if a ∈ s then {a} else 0 := by
  classical
  ext b
  by_cases hba : b = a
  · subst hba
    rw [Multiset.count_filter]
    simp only [ite_true]
    split
    · next h =>
      rw [Multiset.count_singleton_self]
      exact Multiset.count_eq_one_of_mem hs h
    · next h =>
      simp [Multiset.count_eq_zero_of_notMem h]
  · rw [Multiset.count_filter]
    simp only [hba, ite_false]
    split
    · simp [Multiset.count_singleton]; exact hba
    · simp

-- Helper: Tuple.cast preserves indexing
private lemma tuple_cast_index {T : Type} {n m : ℕ} (h : n = m) (t : Tuple T n) (k : Fin m) :
    Tuple.cast h t k = t ⟨k.val, by omega⟩ := by
  subst h; rfl

-- Helper: projection of cast(Fin.append s d) recovers s (first n+1 coords of 2n+1)
private lemma proj_cast_append {T : Type} [ValueType T] {n : ℕ}
    (s : Tuple T (n + 1)) (d : Tuple T n)
    (h : (n + 1) + n = 2 * n + 1) :
    (fun (k : Fin (n + 1)) => (Tuple.cast h (Fin.append s d)) (Fin.castLE (by omega) k)) = s := by
  funext k
  refine (tuple_cast_index h (Fin.append s d) (Fin.castLE (by omega) k)).trans ?_
  show Fin.append s d ⟨(Fin.castLE _ k).val, _⟩ = s k
  simp only [Fin.append, Fin.addCases, Fin.castLE]
  have hlt : k.val < n + 1 := k.isLt
  simp only [dif_pos hlt]
  congr 1

private lemma diffKeyProj_toComposite {T K : Type} [ValueType T] [Zero K] {n : ℕ}
    (ta : AnnotatedTuple T K n) :
    diffKeyProj ta.toComposite = keyEmbed (T := T) (K := K) ta.1 := by
  funext k
  simp [diffKeyProj, keyEmbed, AnnotatedTuple.toComposite]

private lemma diffKeyMap_toComposite {T K : Type} [ValueType T] [Zero K] {n : ℕ}
    (r : AnnotatedRelation T K n) :
    Multiset.map diffKeyProj r.toComposite =
      Multiset.map (keyEmbed (T := T) (K := K)) (r.map Prod.fst) := by
  unfold AnnotatedRelation.toComposite
  erw [Multiset.map_map, Multiset.map_map]
  show Multiset.map (diffKeyProj ∘ fun p => p.toComposite) r =
      Multiset.map ((keyEmbed (T := T) (K := K)) ∘ Prod.fst) r
  refine Multiset.map_congr rfl ?_
  intro ta hta
  simpa [Function.comp] using diffKeyProj_toComposite (T := T) (K := K) ta

private lemma filter_map_section {α β : Type} [DecidableEq α]
    (key : β → α) (f : α → β) (hf : ∀ x, key (f x) = x)
    (s : Multiset α) (hs : s.Nodup) (u : α)
    [DecidablePred (fun x => key x = u)] :
    (s.map f).filter (fun x => key x = u) = if u ∈ s then {f u} else 0 := by
  classical
  rw [Multiset.filter_map]
  have hfilter : s.filter ((fun x => key x = u) ∘ f) = s.filter (· = u) := by
    apply Multiset.filter_congr
    intro x hx
    simp only [Function.comp_apply, hf]
  rw [hfilter, filter_eq_of_nodup hs u]
  split <;> simp

private lemma groupedDedup_filter_key {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r : AnnotatedRelation T K n) (u : Tuple T n) :
    Multiset.filter (fun gb => gb.1 = u) (groupedDedup r) =
      if hu : u ∈ r.map Prod.fst then
        {(u, ((r.filter (fun t => t.1 = u)).map Prod.snd).sum)}
      else 0 := by
  have h := filter_map_section
    (fun x : AnnotatedTuple T K n => x.1)
    (fun u' : Tuple T n => (u', ((r.filter (fun t => t.1 = u')).map Prod.snd).sum))
    (fun _ => rfl) (r.map Prod.fst).dedup (Multiset.nodup_dedup _) u
  simp only [groupedDedup, Multiset.mem_dedup, dite_eq_ite] at h ⊢
  convert h using 1
  by_cases hu : u ∈ r.map Prod.fst <;> simp only [hu, if_true, if_false] <;> rfl

lemma multiset_filter_irrel {α : Type _} {p : α → Prop}
    (dp₁ dp₂ : DecidablePred p) (s : Multiset α) :
    @Multiset.filter α p dp₁ s = @Multiset.filter α p dp₂ s := by
  simpa using
    (@Multiset.filter_congr α p p dp₁ dp₂ s (by
      intro x hx
      rfl))

lemma multiset_dedup_irrel {α : Type _}
    (deq₁ deq₂ : DecidableEq α) (s : Multiset α) :
    @Multiset.dedup α deq₁ s = @Multiset.dedup α deq₂ s := by
  classical
  apply Multiset.ext'
  intro a
  by_cases ha : a ∈ s
  · have ha₁ : a ∈ @Multiset.dedup α deq₁ s := by
      simpa [Multiset.mem_dedup] using ha
    have ha₂ : a ∈ @Multiset.dedup α deq₂ s := by
      simpa [Multiset.mem_dedup] using ha
    rw [Multiset.count_eq_one_of_mem (@Multiset.nodup_dedup α deq₁ s) ha₁]
    rw [Multiset.count_eq_one_of_mem (@Multiset.nodup_dedup α deq₂ s) ha₂]
  · have ha₁ : a ∉ @Multiset.dedup α deq₁ s := by
      simpa [Multiset.mem_dedup] using ha
    have ha₂ : a ∉ @Multiset.dedup α deq₂ s := by
      simpa [Multiset.mem_dedup] using ha
    rw [Multiset.count_eq_zero_of_notMem ha₁, Multiset.count_eq_zero_of_notMem ha₂]

lemma dedup_rewriting_irrel
  [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : Relation (T ⊕ K) (n + 1))
  (deq₁ deq₂ : DecidableEq (Tuple (T ⊕ K) n))
  (dp₁ dp₂ :
    ∀ x : Tuple (T ⊕ K) n,
      DecidablePred (fun u : Tuple (T ⊕ K) (n + 1) =>
        ∀ k' : Fin n, u (Fin.castLE (by simp) k') = x k')) :
    Multiset.map
      (fun x : Tuple (T ⊕ K) n ↦
        Fin.append x fun _ : Fin 1 ↦
          AggFunc.sum.eval
            (Multiset.map (fun x => (#(Fin.last n)).eval x)
              (@Multiset.filter (Tuple (T ⊕ K) (n + 1))
                (fun u ↦ ∀ (k' : Fin n), u (Fin.castLE (by simp) k') = x k')
                (dp₁ x)
                r)))
      (@Multiset.dedup (Tuple (T ⊕ K) n) deq₁
        (Multiset.map (fun x : Tuple (T ⊕ K) (n + 1) => fun k : Fin n => (#(Fin.castLE (by simp) k)).eval x) r)) =
    Multiset.map
      (fun x : Tuple (T ⊕ K) n ↦
        Fin.append x fun _ : Fin 1 ↦
          AggFunc.sum.eval
            (Multiset.map (fun x => (#(Fin.last n)).eval x)
              (@Multiset.filter (Tuple (T ⊕ K) (n + 1))
                (fun x_1 ↦ ∀ (k' : Fin n), x_1 (Fin.castLE (by simp) k') = x k')
                (dp₂ x)
                r)))
      (@Multiset.dedup (Tuple (T ⊕ K) n) deq₂
        (Multiset.map (fun t : Tuple (T ⊕ K) (n + 1) => fun k : Fin n => (#(Fin.castLE (by simp) k)).eval t) r)) := by
  rw [multiset_dedup_irrel deq₁ deq₂]
  refine Multiset.map_congr rfl ?_
  intro x hx
  congr 1
  funext i
  exact congrArg (fun filtered => AggFunc.sum.eval
    (Multiset.map (fun t => (#(Fin.last n)).eval t) filtered))
    (multiset_filter_irrel (dp₁ x) (dp₂ x) r)

lemma Query.rewriting_valid_prod1 {n₁ n:ℕ} [ValueType (T⊕K)]
  (hn: n₁+1+(n₂+1)=n+2)
  (f: (Tuple (T ⊕ K) (n + 2)) → (Tuple (T ⊕ K) (n + 1))):
  ∀ (r: Relation (T⊕K) (n₁+1+(n₂+1))),
  (r.cast hn).map f = r.map (λ t ↦ f (t.cast hn))
    := by
  intro r
  exact (congrArg (Multiset.map f) ((Relation.cast_eq r (r.cast hn) hn).mp rfl)).trans
    (Multiset.map_map f (fun t => Tuple.cast hn t) r)

lemma Query.rewriting_append_left
  (t₁: Tuple T n₁)
  (t₂: Tuple T n₂)
  (hn: n₁+n₂=n)
  (k: Fin n)
  (hk: k<n₁):
  (hn ▸ Fin.append t₁ t₂) k = t₁ (k.castLT hk) := by
  subst hn
  simp[Fin.append,Fin.addCases,hk]

lemma Query.rewriting_append_right
  (t₁: Tuple T n₁)
  (t₂: Tuple T n₂)
  (hn: n₁+n₂=n)
  (k: Fin n)
  (hk: ¬k<n₁):
  (hn ▸ Fin.append t₁ t₂) k = t₂ (⟨↑k-n₁, by omega⟩) := by
  subst hn
  simp[Fin.append,Fin.addCases,hk]
  apply congrArg
  refine Fin.eq_of_val_eq ?_
  simp

private lemma diffJoin1Prop_cast_append_iff {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (s : Tuple (T ⊕ K) (n + 1)) (d : Tuple (T ⊕ K) n)
    (h : (n + 1) + n = 2 * n + 1) :
    diffJoin1Prop (Tuple.cast h (Fin.append s d)) ↔ d = diffKeyProj s := by
  constructor
  · intro hs
    funext k
    have hk := hs k
    have hkleft : (k.castLE (by omega) : Fin (2 * n + 1)) < n + 1 := by
      show k.1 < n + 1
      omega
    have hleft :
        Tuple.cast h (Fin.append s d) (k.castLE (by omega)) = s (k.castLE (by simp)) := by
      exact Query.rewriting_append_left s d h (k := k.castLE (by omega)) hkleft
    have hright :
        Tuple.cast h (Fin.append s d) (Fin.ofNat (2 * n + 1) (↑k + n + 1)) = d k := by
      have hmod : (↑k + n + 1) % (2 * n + 1) = ↑k + n + 1 := by
        apply Nat.mod_eq_of_lt
        omega
      have hknot : ¬ Fin.ofNat (2 * n + 1) (↑k + n + 1) < n + 1 := by
        simp [Fin.ofNat, hmod]
      have hlem := Query.rewriting_append_right s d h
        (k := Fin.ofNat (2 * n + 1) (↑k + n + 1)) hknot
      have hidx : (⟨↑(Fin.ofNat (2 * n + 1) (↑k + n + 1)) - (n + 1), by
          simp only [Fin.ofNat, hmod]; omega⟩ : Fin n) = k := by
        apply Fin.ext
        simp only [Fin.ofNat, hmod]
        omega
      rw [hidx] at hlem
      exact hlem
    rw [hleft, hright] at hk
    simpa [diffKeyProj] using hk.symm
  · intro hsd
    subst hsd
    intro k
    have hkleft : (k.castLE (by omega) : Fin (2 * n + 1)) < n + 1 := by
      show k.1 < n + 1
      omega
    have hleft :
        Tuple.cast h (Fin.append s (diffKeyProj s)) (k.castLE (by omega)) = s (k.castLE (by simp)) := by
      exact Query.rewriting_append_left s (diffKeyProj s) h (k := k.castLE (by omega)) hkleft
    have hright :
        Tuple.cast h (Fin.append s (diffKeyProj s)) (Fin.ofNat (2 * n + 1) (↑k + n + 1)) =
          diffKeyProj s k := by
      have hmod : (↑k + n + 1) % (2 * n + 1) = ↑k + n + 1 := by
        apply Nat.mod_eq_of_lt
        omega
      have hknot : ¬ Fin.ofNat (2 * n + 1) (↑k + n + 1) < n + 1 := by
        simp [Fin.ofNat, hmod]
      have hlem := Query.rewriting_append_right s (diffKeyProj s) h
        (k := Fin.ofNat (2 * n + 1) (↑k + n + 1)) hknot
      rw [show (⟨↑(Fin.ofNat (2 * n + 1) (↑k + n + 1)) - (n + 1), by
          simp only [Fin.ofNat, hmod]; omega⟩ : Fin n) = k from
        Fin.ext (by simp only [Fin.ofNat, hmod]; omega)] at hlem
      exact hlem
    rw [hleft, hright]
    simp [diffKeyProj]

private lemma diffJoin2Prop_cast_append_iff {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (s d : Tuple (T ⊕ K) (n + 1))
    (h : (n + 1) + (n + 1) = 2 * n + 2) :
    diffJoin2Prop (Tuple.cast h (Fin.append s d)) ↔ diffKeyProj d = diffKeyProj s := by
  constructor
  · intro hs
    funext k
    have hk := hs k
    have hkleft : (k.castLE (by omega) : Fin (2 * n + 2)) < n + 1 := by
      show k.1 < n + 1
      omega
    have hleft :
        Tuple.cast h (Fin.append s d) (k.castLE (by omega)) = s (k.castLE (by simp)) := by
      exact Query.rewriting_append_left s d h (k := k.castLE (by omega)) hkleft
    have hright :
        Tuple.cast h (Fin.append s d) (Fin.ofNat (2 * n + 2) (↑k + n + 1)) =
          d (k.castLE (by simp)) := by
      have hmod : (↑k + n + 1) % (2 * n + 2) = ↑k + n + 1 := by
        apply Nat.mod_eq_of_lt
        omega
      have hknot : ¬ Fin.ofNat (2 * n + 2) (↑k + n + 1) < n + 1 := by
        simp [Fin.ofNat, hmod]
      have hlem := Query.rewriting_append_right s d h
        (k := Fin.ofNat (2 * n + 2) (↑k + n + 1)) hknot
      have hval : ↑(Fin.ofNat (2 * n + 2) (↑k + n + 1)) = ↑k + n + 1 := by
        rw [Fin.val_ofNat]; exact hmod
      rw [show (⟨↑(Fin.ofNat (2 * n + 2) (↑k + n + 1)) - (n + 1), by
          omega⟩ : Fin (n + 1)) = k.castLE (by simp) from
        Fin.ext (by simp only [Fin.val_castLE, hval]; omega)] at hlem
      exact hlem
    rw [hleft, hright] at hk
    simpa [diffKeyProj] using hk.symm
  · intro hsd k
    have hk := congrFun hsd k
    have hkleft : (k.castLE (by omega) : Fin (2 * n + 2)) < n + 1 := by
      show k.1 < n + 1
      omega
    have hleft :
        Tuple.cast h (Fin.append s d) (k.castLE (by omega)) = s (k.castLE (by simp)) := by
      exact Query.rewriting_append_left s d h (k := k.castLE (by omega)) hkleft
    have hright :
        Tuple.cast h (Fin.append s d) (Fin.ofNat (2 * n + 2) (↑k + n + 1)) =
          d (k.castLE (by simp)) := by
      have hmod : (↑k + n + 1) % (2 * n + 2) = ↑k + n + 1 := by
        apply Nat.mod_eq_of_lt
        omega
      have hknot : ¬ Fin.ofNat (2 * n + 2) (↑k + n + 1) < n + 1 := by
        simp [Fin.ofNat, hmod]
      have hlem := Query.rewriting_append_right s d h
        (k := Fin.ofNat (2 * n + 2) (↑k + n + 1)) hknot
      have hval : ↑(Fin.ofNat (2 * n + 2) (↑k + n + 1)) = ↑k + n + 1 := by
        rw [Fin.val_ofNat]; exact hmod
      rw [show (⟨↑(Fin.ofNat (2 * n + 2) (↑k + n + 1)) - (n + 1), by
          omega⟩ : Fin (n + 1)) = k.castLE (by simp) from
        Fin.ext (by simp only [Fin.val_castLE, hval]; omega)] at hlem
      exact hlem
    rw [hleft, hright]
    simpa [diffKeyProj] using hk.symm

private lemma diffJoin2Prop_append_grouped_iff {T K : Type} [ValueType T] [SemiringWithMonus K]
    [HasAltLinearOrder K] {n : ℕ} (u : Tuple T n) (α : K) (gb : AnnotatedTuple T K n)
    (hcast : (n + 1) + (n + 1) = 2 * n + 2) :
    diffJoin2Prop
      (Tuple.cast hcast
        (Fin.append (AnnotatedTuple.toComposite (u, α)) gb.toComposite)) ↔ gb.1 = u := by
  rw [diffJoin2Prop_cast_append_iff
      (s := AnnotatedTuple.toComposite (u, α))
      (d := gb.toComposite)
      (h := hcast)]
  rw [diffKeyProj_toComposite gb, diffKeyProj_toComposite (u, α)]
  constructor
  · intro hkey
    exact keyEmbed_injective (T := T) (K := K) hkey
  · intro hkey
    subst hkey
    rfl

private lemma diffProj2_append_grouped {T K : Type} [ValueType T] [SemiringWithMonus K]
    [HasAltLinearOrder K] {n : ℕ} (u : Tuple T n) (α β : K) :
    diffProj2
      (Tuple.cast (by omega)
        (Fin.append (AnnotatedTuple.toComposite (u, α))
          (AnnotatedTuple.toComposite (u, β)))) =
      AnnotatedTuple.toComposite (u, α - β) := by
  let hcast : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  funext k
  by_cases hk : ↑k < n
  · dsimp only [diffProj2]
    rw [dif_pos hk]
    refine (tuple_cast_index hcast _ _).trans ?_
    simp [AnnotatedTuple.toComposite, Fin.append, Fin.addCases, hk]
  · have hkLast : k = Fin.last n := by
      apply Fin.eq_of_val_eq
      exact Nat.eq_of_lt_succ_of_not_lt k.2 hk
    subst hkLast
    have hmod : n % (2 * n + 2) = n := by
      apply Nat.mod_eq_of_lt
      omega
    have hleftAnn :
        Tuple.cast hcast
            (Fin.append (AnnotatedTuple.toComposite (u, α)) (AnnotatedTuple.toComposite (u, β)))
            (Fin.ofNat (2 * n + 2) n) = Sum.inr α := by
      erw [tuple_cast_index]
      simp [Fin.ofNat, hmod, AnnotatedTuple.toComposite, Fin.append, Fin.addCases]
    have hrightAnn :
        Tuple.cast hcast
            (Fin.append (AnnotatedTuple.toComposite (u, α)) (AnnotatedTuple.toComposite (u, β)))
            (Fin.last (2 * n + 1)) = Sum.inr β := by
      have hnot1 : ¬ ((2 * n : ℕ) < n) := by omega
      have hnot2 : ¬ (((2 * n - n : ℕ)) < n) := by omega
      erw [tuple_cast_index]
      simp [AnnotatedTuple.toComposite, Fin.append, Fin.addCases, Fin.last, hnot1, hnot2]
    calc
      diffProj2
          (Tuple.cast hcast
            (Fin.append (AnnotatedTuple.toComposite (u, α))
              (AnnotatedTuple.toComposite (u, β))))
          (Fin.last n) =
        Tuple.cast hcast
            (Fin.append (AnnotatedTuple.toComposite (u, α)) (AnnotatedTuple.toComposite (u, β)))
            (Fin.ofNat (2 * n + 2) n) -
          Tuple.cast hcast
            (Fin.append (AnnotatedTuple.toComposite (u, α)) (AnnotatedTuple.toComposite (u, β)))
            (Fin.last (2 * n + 1)) := by
          simp [diffProj2]
      _ = Sum.inr α - Sum.inr β := by rw [hleftAnn, hrightAnn]
      _ = Sum.inr (α - β) := by rfl
      _ = AnnotatedTuple.toComposite (u, α - β) (Fin.last n) := by
          symm
          simp [AnnotatedTuple.toComposite, Fin.append, Fin.addCases, Fin.last]

private lemma diff_present_singleton {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r : AnnotatedRelation T K n) (u : Tuple T n) (α : K) :
    Multiset.map diffProj2
      (Multiset.filter diffJoin2Prop
        (Relation.cast (by omega)
          (Multiset.map (Fin.append (AnnotatedTuple.toComposite (u, α))) (groupedDedup r).toComposite))) =
      if hu : u ∈ Multiset.map Prod.fst r then
        {AnnotatedTuple.toComposite (u, α - ((r.filter (fun t => t.1 = u)).map Prod.snd).sum)}
      else 0 := by
  classical
  unfold AnnotatedRelation.toComposite
  let hcast : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  erw [relation_cast_map (h := hcast)
      (f := Fin.append (AnnotatedTuple.toComposite (u, α)))]
  set g : Multiset (AnnotatedTuple T K n) := groupedDedup r with hg
  -- Fuse the maps and push the filter inward (erw bridges the differing `DecidablePred` instance).
  erw [Multiset.map_map, Multiset.filter_map, Multiset.map_map]
  -- The filter predicate is equivalent to the key projection equality on `g`.
  have hpred :
      Multiset.filter
          (diffJoin2Prop ∘
            (fun x : Tuple (T ⊕ K) (n + 1) =>
              Tuple.cast hcast (Fin.append (AnnotatedTuple.toComposite (u, α)) x)) ∘
            fun p : AnnotatedTuple T K n => p.toComposite)
          g =
        Multiset.filter (fun gb => gb.1 = u) g := by
    apply Multiset.filter_congr
    intro gb hgb
    constructor
    · intro h
      exact (diffJoin2Prop_append_grouped_iff (u := u) (α := α) (gb := gb) hcast).mp h
    · intro h
      exact (diffJoin2Prop_append_grouped_iff (u := u) (α := α) (gb := gb) hcast).mpr h
  erw [hpred]
  rw [hg, groupedDedup_filter_key]
  by_cases hu : u ∈ Multiset.map Prod.fst r
  · rw [dif_pos hu, dif_pos hu]
    show
      Multiset.map
          (diffProj2 ∘
            (fun x : Tuple (T ⊕ K) (n + 1) =>
              Tuple.cast hcast (Fin.append (AnnotatedTuple.toComposite (u, α)) x)) ∘
            fun p : AnnotatedTuple T K n => p.toComposite)
          ((u, ((r.filter (fun t => t.1 = u)).map Prod.snd).sum) ::ₘ 0) = _
    erw [Multiset.map_cons, Multiset.map_zero]
    have hβ := diffProj2_append_grouped (u := u) (α := α)
        (β := ((r.filter (fun t => t.1 = u)).map Prod.snd).sum)
    simp only [Function.comp, AnnotatedTuple.toComposite] at hβ ⊢
    rw [hβ]
    rfl
  · rw [dif_neg hu, dif_neg hu]
    simp only [Multiset.map_zero]

private lemma diff_present_ra_aux {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r₁ r₂ : AnnotatedRelation T K n) :
    AnnotatedRelation.toComposite
      (((r₁.filter (fun ta => ta.1 ∈ Multiset.map Prod.fst r₂)).map
        (fun x => (x.1, x.2 - ((r₂.filter (fun t => t.1 = x.1)).map Prod.snd).sum)))) =
    Multiset.map diffProj2
      (Multiset.filter diffJoin2Prop
        (Relation.cast (by omega) (r₁.toComposite * (groupedDedup r₂).toComposite))) := by
  classical
  induction r₁ using Multiset.induction_on with
  | empty =>
      show AnnotatedRelation.toComposite
            (Multiset.map _ (Multiset.filter _ (0 : Multiset (AnnotatedTuple T K n)))) =
          Multiset.map diffProj2
            (Multiset.filter diffJoin2Prop
              (Relation.cast _
                (AnnotatedRelation.toComposite (0 : AnnotatedRelation T K n) *
                  (groupedDedup r₂).toComposite)))
      erw [Multiset.filter_zero, Multiset.map_zero]
      show (0 : Relation (T ⊕ K) (n + 1)) = _
      rw [show AnnotatedRelation.toComposite (0 : AnnotatedRelation T K n)
            = (0 : Relation (T ⊕ K) (n + 1)) from Multiset.map_zero _,
          relation_zero_mul, relation_cast_zero]
      erw [Multiset.filter_zero, Multiset.map_zero]
      rfl
  | @cons ta r₁ ih =>
      rcases ta with ⟨u, α⟩
      let hcast : (n + 1) + (n + 1) = 2 * n + 2 := by omega
      have hprod :
          Multiset.map
              (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) (n + 1)) => Fin.append p.1 p.2)
              (Multiset.product
                (AnnotatedTuple.toComposite (u, α) ::ₘ AnnotatedRelation.toComposite r₁)
                (AnnotatedRelation.toComposite (groupedDedup r₂))) =
            Multiset.map (Fin.append (AnnotatedTuple.toComposite (u, α)))
              (AnnotatedRelation.toComposite (groupedDedup r₂)) +
            Multiset.map
              (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) (n + 1)) => Fin.append p.1 p.2)
              (Multiset.product
                (AnnotatedRelation.toComposite r₁)
                (AnnotatedRelation.toComposite (groupedDedup r₂))) := by
        simpa using
          (relation_mul_cons (s := AnnotatedTuple.toComposite (u, α))
            (S := AnnotatedRelation.toComposite r₁)
            (D := AnnotatedRelation.toComposite (groupedDedup r₂)))
      simp only [AnnotatedRelation.toComposite]
      erw [Multiset.map_map, Multiset.filter_cons, Multiset.map_add, Multiset.map_cons]
      change
        Multiset.map
            (fun x ↦
              AnnotatedTuple.toComposite
                (x.1, x.2 - (Multiset.map Prod.snd (Multiset.filter (fun t ↦ t.1 = x.1) r₂)).sum))
            (if u ∈ Multiset.map Prod.fst r₂ then {(u, α)} else 0) +
          Multiset.map
            (fun x ↦
              AnnotatedTuple.toComposite
                (x.1, x.2 - (Multiset.map Prod.snd (Multiset.filter (fun t ↦ t.1 = x.1) r₂)).sum))
            (Multiset.filter (fun ta ↦ ta.1 ∈ Multiset.map Prod.fst r₂) r₁) =
        Multiset.map diffProj2
          (Multiset.filter diffJoin2Prop
            (Relation.cast hcast
              (Multiset.map
                (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) (n + 1)) => Fin.append p.1 p.2)
                (Multiset.product
                  (AnnotatedTuple.toComposite (u, α) ::ₘ AnnotatedRelation.toComposite r₁)
                  (AnnotatedRelation.toComposite (groupedDedup r₂))))))
      have key :
          Relation.cast hcast
              (Multiset.map (fun p ↦ Fin.append p.1 p.2)
                ((AnnotatedTuple.toComposite (u, α) ::ₘ AnnotatedRelation.toComposite r₁).product
                  (groupedDedup r₂).toComposite)) =
            Relation.cast hcast
                (Multiset.map (Fin.append (AnnotatedTuple.toComposite (u, α)))
                  (groupedDedup r₂).toComposite) +
              Relation.cast hcast
                (Multiset.map (fun p ↦ Fin.append p.1 p.2)
                  (Multiset.product (AnnotatedRelation.toComposite r₁)
                    (groupedDedup r₂).toComposite)) :=
        (congrArg (Relation.cast hcast) hprod).trans (relation_cast_add hcast _ _)
      erw [key, Multiset.filter_add, Multiset.map_add, diff_present_singleton]
      by_cases hu : u ∈ Multiset.map Prod.fst r₂
      · rw [if_pos hu]
        simp only [Multiset.map_singleton]
        have ih' :
            Multiset.map
                (fun x =>
                  AnnotatedTuple.toComposite
                    (x.1, x.2 - (Multiset.map Prod.snd (Multiset.filter (fun t => t.1 = x.1) r₂)).sum))
                (Multiset.filter (fun ta : AnnotatedTuple T K n => ta.1 ∈ Multiset.map Prod.fst r₂) r₁) =
              Multiset.map diffProj2
                (Multiset.filter diffJoin2Prop
                  (Relation.cast hcast
                    (Multiset.map (fun p ↦ Fin.append p.1 p.2)
                      (Multiset.product (AnnotatedRelation.toComposite r₁)
                        (groupedDedup r₂).toComposite)))) := by
          simp only [AnnotatedRelation.toComposite, Relation.cast, HMul.hMul] at ih ⊢
          exact (Multiset.map_map _ _ _).symm.trans ih
        have hhead :
            (if h : u ∈ Multiset.map Prod.fst r₂ then
                {AnnotatedTuple.toComposite
                    (u, α - ((r₂.filter (fun t => t.1 = u)).map Prod.snd).sum)}
              else 0) =
              ({AnnotatedTuple.toComposite
                  (u, α - ((r₂.filter (fun t => t.1 = u)).map Prod.snd).sum)} :
                Multiset (Tuple (T ⊕ K) (n + 1))) := by
          exact if_pos hu
        rw [hhead]
        exact congrArg
          (Multiset.cons
            (AnnotatedTuple.toComposite
              (u, α - ((r₂.filter (fun t => t.1 = u)).map Prod.snd).sum)))
          ih'
      · rw [if_neg hu]
        have ih' :
            Multiset.map
                (fun x =>
                  AnnotatedTuple.toComposite
                    (x.1, x.2 - (Multiset.map Prod.snd (Multiset.filter (fun t => t.1 = x.1) r₂)).sum))
                (Multiset.filter (fun ta : AnnotatedTuple T K n => ta.1 ∈ Multiset.map Prod.fst r₂) r₁) =
              Multiset.map diffProj2
                (Multiset.filter diffJoin2Prop
                  (Relation.cast hcast
                    (Multiset.map (fun p ↦ Fin.append p.1 p.2)
                      (Multiset.product (AnnotatedRelation.toComposite r₁)
                        (groupedDedup r₂).toComposite)))) := by
          simp only [AnnotatedRelation.toComposite, Relation.cast, HMul.hMul] at ih ⊢
          exact (Multiset.map_map _ _ _).symm.trans ih
        have hhead :
            (if h : u ∈ Multiset.map Prod.fst r₂ then
                {AnnotatedTuple.toComposite
                    (u, α - ((r₂.filter (fun t => t.1 = u)).map Prod.snd).sum)}
              else 0) =
              (0 : Multiset (Tuple (T ⊕ K) (n + 1))) := by
          exact if_neg hu
        rw [hhead]
        simp only [Multiset.map_zero, Multiset.zero_add]
        exact ih'

private lemma diffJoinCond1_eval_iff {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (x : Tuple (T ⊕ K) (2 * n + 1)) :
    (((List.range n).map
      (fun k =>
        @DBFilter.BT (T ⊕ K) (2 * n + 1)
          (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
      (fun t t' => DBFilter.And t t') DBFilter.True).eval x ↔ diffJoin1Prop x := by
  rw [dbfilter_foldr_and_true_eval_iff]
  constructor
  · intro h k
    have hk : k.1 ∈ List.range n := by
      simp [List.mem_range, k.2]
    have hmem :
        @DBFilter.BT (T ⊕ K) (2 * n + 1)
          (#(Fin.ofNat _ k.1) == #(Fin.ofNat _ (k.1 + n + 1))) ∈
        (List.range n).map
          (fun k =>
            @DBFilter.BT (T ⊕ K) (2 * n + 1)
              (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1)))) := by
      exact List.mem_map.mpr ⟨k.1, hk, by simp⟩
    have hkEq :
        (k.castLE (show n ≤ 2 * n + 1 by omega) : Fin (2 * n + 1)) =
          Fin.ofNat (2 * n + 1) k.1 := by
      apply Fin.eq_of_val_eq
      simp [Fin.ofNat]
      symm
      exact Nat.mod_eq_of_lt (by omega)
    rw [hkEq]
    simpa [diffJoin1Prop, DBFilter.eval, BoolTerm.eval, Term.eval] using h _ hmem
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨k, hk, rfl⟩
    have hk' : k < n := by
      simpa using List.mem_range.mp hk
    let kf : Fin n := ⟨k, hk'⟩
    have hkEq :
        (kf.castLE (show n ≤ 2 * n + 1 by omega) : Fin (2 * n + 1)) =
          Fin.ofNat (2 * n + 1) k := by
      apply Fin.eq_of_val_eq
      simp [kf, Fin.ofNat]
      symm
      exact Nat.mod_eq_of_lt (by omega)
    change x (Fin.ofNat (2 * n + 1) k) = x (Fin.ofNat (2 * n + 1) (k + n + 1))
    rw [← hkEq]
    exact h kf

private lemma diffJoinCond2_eval_iff {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (x : Tuple (T ⊕ K) (2 * n + 2)) :
    (((List.range n).map
      (fun k =>
        @DBFilter.BT (T ⊕ K) (2 * n + 2)
          (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
      (fun t t' => DBFilter.And t t') DBFilter.True).eval x ↔ diffJoin2Prop x := by
  rw [dbfilter_foldr_and_true_eval_iff]
  constructor
  · intro h k
    have hk : k.1 ∈ List.range n := by
      simp [List.mem_range, k.2]
    have hmem :
        @DBFilter.BT (T ⊕ K) (2 * n + 2)
          (#(Fin.ofNat _ k.1) == #(Fin.ofNat _ (k.1 + n + 1))) ∈
        (List.range n).map
          (fun k =>
            @DBFilter.BT (T ⊕ K) (2 * n + 2)
              (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1)))) := by
      exact List.mem_map.mpr ⟨k.1, hk, by simp⟩
    have hkEq :
        (k.castLE (show n ≤ 2 * n + 2 by omega) : Fin (2 * n + 2)) =
          Fin.ofNat (2 * n + 2) k.1 := by
      apply Fin.eq_of_val_eq
      simp [Fin.ofNat]
      symm
      exact Nat.mod_eq_of_lt (by omega)
    rw [hkEq]
    simpa [diffJoin2Prop, DBFilter.eval, BoolTerm.eval, Term.eval] using h _ hmem
  · intro h φ hφ
    rcases List.mem_map.mp hφ with ⟨k, hk, rfl⟩
    have hk' : k < n := by
      simpa using List.mem_range.mp hk
    let kf : Fin n := ⟨k, hk'⟩
    have hkEq :
        (kf.castLE (show n ≤ 2 * n + 2 by omega) : Fin (2 * n + 2)) =
          Fin.ofNat (2 * n + 2) k := by
      apply Fin.eq_of_val_eq
      simp [kf, Fin.ofNat]
      symm
      exact Nat.mod_eq_of_lt (by omega)
    change x (Fin.ofNat (2 * n + 2) k) = x (Fin.ofNat (2 * n + 2) (k + n + 1))
    rw [← hkEq]
    exact h kf

private lemma diffJoinCond1_filter_eq {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (s : Multiset (Tuple (T ⊕ K) (2 * n + 1))) :
    @Multiset.filter _
      (((List.range n).map
        (fun k =>
          @DBFilter.BT (T ⊕ K) (2 * n + 1)
            (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
        (fun t t' => DBFilter.And t t') DBFilter.True).eval
      ((((List.range n).map
        (fun k =>
          @DBFilter.BT (T ⊕ K) (2 * n + 1)
            (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
        (fun t t' => DBFilter.And t t') DBFilter.True).evalDecidable)
      s =
    Multiset.filter diffJoin1Prop s := by
  apply Multiset.filter_congr
  intro x hx
  exact diffJoinCond1_eval_iff (x := x)

private lemma diffJoinCond2_filter_eq {T K : Type} [ValueType (T ⊕ K)] {n : ℕ}
    (s : Multiset (Tuple (T ⊕ K) (2 * n + 2))) :
    @Multiset.filter _
      (((List.range n).map
        (fun k =>
          @DBFilter.BT (T ⊕ K) (2 * n + 2)
            (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
        (fun t t' => DBFilter.And t t') DBFilter.True).eval
      ((((List.range n).map
        (fun k =>
          @DBFilter.BT (T ⊕ K) (2 * n + 2)
            (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
        (fun t t' => DBFilter.And t t') DBFilter.True).evalDecidable)
      s =
    Multiset.filter diffJoin2Prop s := by
  apply Multiset.filter_congr
  intro x hx
  exact diffJoinCond2_eval_iff (x := x)

private lemma diff_absent_predicate_eq {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r₁ r₂ : AnnotatedRelation T K n) :
    Multiset.filter
      (fun t : Tuple (T ⊕ K) (n + 1) => t.fromComposite.1 ∉ Multiset.map Prod.fst r₂)
      r₁.toComposite =
    Multiset.filter
      (fun t : Tuple (T ⊕ K) (n + 1) =>
        diffKeyProj t ∈
          (Multiset.map diffKeyProj r₁.toComposite).dedup -
            (Multiset.map diffKeyProj r₂.toComposite).dedup)
      r₁.toComposite := by
  classical
  apply Multiset.filter_congr
  intro t ht
  rcases Multiset.mem_map.mp ht with ⟨ta, hta, rfl⟩
  rw [Tuple.fromComposite_toComposite]
  rw [diffKeyProj_toComposite, diffKeyMap_toComposite, diffKeyMap_toComposite]
  rw [mem_dedup_sub_dedup]
  constructor
  · intro hnot
    constructor
    · exact Multiset.mem_map_of_mem (keyEmbed (T := T) (K := K)) (Multiset.mem_map_of_mem Prod.fst hta)
    · intro hmem
      rcases Multiset.mem_map.mp hmem with ⟨u, hu, huEq⟩
      exact hnot (by
        have : u = ta.1 := keyEmbed_injective (T := T) (K := K) huEq
        simpa [this] using hu)
  · rintro ⟨_, hnot⟩ hu
    exact hnot (Multiset.mem_map_of_mem (keyEmbed (T := T) (K := K)) hu)

private lemma diff_absent_ra_aux {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r : Relation (T ⊕ K) (n + 1)) (s : Multiset (Tuple (T ⊕ K) n))
    (hs : s.Nodup) :
    Multiset.map diffProj1
      (Multiset.filter diffJoin1Prop
        (Relation.cast (by omega)
          (Multiset.map
            (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) n) => Fin.append p.1 p.2)
            (Multiset.product r s)))) =
    Multiset.filter (fun t => diffKeyProj t ∈ s) r := by
  classical
  induction r using Multiset.induction_on with
  | empty =>
      have hcast0 : (n + 1) + n = 2 * n + 1 := by omega
      have hcastmul0 :
          Relation.cast hcast0
              (Multiset.map (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) n) => Fin.append p.1 p.2)
                (Multiset.product (0 : Relation (T ⊕ K) (n + 1)) s)) =
            (0 : Relation (T ⊕ K) (2 * n + 1)) :=
        (congrArg (Relation.cast hcast0) (relation_zero_mul (n₁ := n + 1) (n₂ := n) s)).trans
          (relation_cast_zero hcast0)
      erw [hcastmul0]
      erw [Multiset.filter_zero, Multiset.map_zero, Multiset.filter_zero]
  | @cons t r ih =>
      let hcast : (n + 1) + n = 2 * n + 1 := by omega
      have hprod :
          Multiset.map
              (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) n) => Fin.append p.1 p.2)
              (Multiset.product (t ::ₘ r) s) =
            Multiset.map (Fin.append t) s +
              Multiset.map
                (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) n) => Fin.append p.1 p.2)
                (Multiset.product r s) := by
        exact relation_mul_cons (s := t) (S := r) (D := s)
      have hsingle :
          Multiset.map diffProj1
            (Multiset.filter diffJoin1Prop
              (Relation.cast hcast (Multiset.map (Fin.append t) s))) =
            if diffKeyProj t ∈ s then {t} else 0 := by
        erw [relation_cast_map (h := hcast) (f := Fin.append t)]
        erw [Multiset.filter_map, Multiset.map_map]
        have hpred :
            Multiset.filter
                (diffJoin1Prop ∘ fun x : Tuple (T ⊕ K) n => Tuple.cast hcast (Fin.append t x))
                s =
              Multiset.filter (fun x : Tuple (T ⊕ K) n => x = diffKeyProj t) s := by
          apply Multiset.filter_congr
          intro d hd
          simpa [Function.comp] using
            (diffJoin1Prop_cast_append_iff (s := t) (d := d) (h := hcast))
        have hmapEq :
            Multiset.map (diffProj1 ∘ fun x : Tuple (T ⊕ K) n => Tuple.cast hcast (Fin.append t x))
              (Multiset.filter (diffJoin1Prop ∘ fun x : Tuple (T ⊕ K) n => Tuple.cast hcast (Fin.append t x)) s) =
            Multiset.map (diffProj1 ∘ fun x : Tuple (T ⊕ K) n => Tuple.cast hcast (Fin.append t x))
              (Multiset.filter (fun x : Tuple (T ⊕ K) n => x = diffKeyProj t) s) := by
          exact congrArg (Multiset.map (diffProj1 ∘ fun x : Tuple (T ⊕ K) n => Tuple.cast hcast (Fin.append t x))) hpred
        refine hmapEq.trans ?_
        erw [filter_eq_of_nodup hs (diffKeyProj t)]
        by_cases hmem : diffKeyProj t ∈ s
        · simp only [if_pos hmem]
          show
            Multiset.map (diffProj1 ∘ fun x : Tuple (T ⊕ K) n => Tuple.cast hcast (Fin.append t x))
                (diffKeyProj t ::ₘ 0) = {t}
          erw [Multiset.map_cons, Multiset.map_zero]
          have hproj :
              diffProj1 (Tuple.cast hcast (Fin.append t (diffKeyProj t))) = t := by
            exact proj_cast_append (s := t) (d := diffKeyProj t) (h := hcast)
          simp only [Function.comp]
          rw [hproj]
          rfl
        · simp only [if_neg hmem]
          rfl
      simp only [Multiset.filter_cons]
      have key :
          Relation.cast hcast
              (Multiset.map (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) n) => Fin.append p.1 p.2)
                (Multiset.product (t ::ₘ r) s)) =
            Relation.cast hcast (Multiset.map (Fin.append t) s) +
              Relation.cast hcast
                (Multiset.map (fun (p : Tuple (T ⊕ K) (n + 1) × Tuple (T ⊕ K) n) => Fin.append p.1 p.2)
                  (Multiset.product r s)) :=
        (congrArg (Relation.cast hcast) hprod).trans (relation_cast_add hcast _ _)
      erw [key, Multiset.filter_add, Multiset.map_add, hsingle, ih]

private lemma diff_absent_branch_surface {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r₁ r₂ : AnnotatedRelation T K n) :
    Multiset.filter
      (fun t : Tuple (T ⊕ K) (n + 1) => t.fromComposite.1 ∉ Multiset.map Prod.fst r₂)
      r₁.toComposite =
    Multiset.map diffProj1
      (Multiset.filter
        (((List.range n).map
          (fun k =>
            @DBFilter.BT (T ⊕ K) (2 * n + 1)
              (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
          (fun t t' => DBFilter.And t t') DBFilter.True).eval
        (Relation.cast (by omega)
          (Multiset.map
            (fun p => Fin.append p.1 p.2)
            (Multiset.product r₁.toComposite
              ((Multiset.map diffKeyProj r₁.toComposite).dedup -
               (Multiset.map diffKeyProj r₂.toComposite).dedup))))) := by
  let D : Multiset (Tuple (T ⊕ K) n) :=
    (Multiset.map diffKeyProj r₁.toComposite).dedup -
      (Multiset.map diffKeyProj r₂.toComposite).dedup
  let S : Relation (T ⊕ K) (2 * n + 1) :=
    Relation.cast (by omega)
      (Multiset.map
        (fun p => Fin.append p.1 p.2)
        (Multiset.product r₁.toComposite D))
  have hD : D.Nodup := by
    dsimp [D]
    exact nodup_dedup_sub _ _
  have hpred :
      Multiset.filter
        (fun t : Tuple (T ⊕ K) (n + 1) => t.fromComposite.1 ∉ Multiset.map Prod.fst r₂)
        r₁.toComposite =
      Multiset.filter (fun t : Tuple (T ⊕ K) (n + 1) => diffKeyProj t ∈ D) r₁.toComposite := by
    dsimp [D]
    exact diff_absent_predicate_eq (r₁ := r₁) (r₂ := r₂)
  have hra :
      Multiset.map diffProj1 (Multiset.filter diffJoin1Prop S) =
        Multiset.filter (fun t => diffKeyProj t ∈ D) r₁.toComposite := by
    dsimp [S]
    exact diff_absent_ra_aux (r := r₁.toComposite) (s := D) (hs := hD)
  have hcond :
      Multiset.filter
          (((List.range n).map
            (fun k =>
              @DBFilter.BT (T ⊕ K) (2 * n + 1)
                (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
            (fun t t' => DBFilter.And t t') DBFilter.True).eval
          S =
        Multiset.filter diffJoin1Prop S :=
    diffJoinCond1_filter_eq (s := S)
  have hcond' :
      Multiset.map diffProj1 (Multiset.filter diffJoin1Prop S) =
        Multiset.map diffProj1
          (Multiset.filter
            (((List.range n).map
              (fun k =>
                @DBFilter.BT (T ⊕ K) (2 * n + 1)
                  (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
              (fun t t' => DBFilter.And t t') DBFilter.True).eval
            S) := by
    simpa using congrArg (Multiset.map diffProj1) hcond.symm
  have hmain :
      Multiset.filter
        (fun t : Tuple (T ⊕ K) (n + 1) => t.fromComposite.1 ∉ Multiset.map Prod.fst r₂)
        r₁.toComposite =
      Multiset.map diffProj1
        (Multiset.filter
          (((List.range n).map
            (fun k =>
              @DBFilter.BT (T ⊕ K) (2 * n + 1)
                (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
            (fun t t' => DBFilter.And t t') DBFilter.True).eval
          S) := by
    exact hpred.trans (hra.symm.trans hcond')
  simp only [S, D] at hmain
  exact hmain

private lemma diff_present_lookup_to_sum {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r₁ r₂ : AnnotatedRelation T K n) :
    AnnotatedRelation.toComposite
      ((r₁.filter (fun ta => ta.1 ∈ Multiset.map Prod.fst r₂)).map
        (fun x => (x.1, x.2 - groupByKeyLookup r₂ x.1))) =
    AnnotatedRelation.toComposite
      ((r₁.filter (fun ta => ta.1 ∈ Multiset.map Prod.fst r₂)).map
        (fun x => (x.1, x.2 - ((r₂.filter (fun t => t.1 = x.1)).map Prod.snd).sum))) := by
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  congr
  exact groupByKeyLookup_eq_sum (r := r₂) x.1

private lemma groupedDedup_toComposite_eq_rewritingQuery {T K : Type} [ValueType T]
    [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r : AnnotatedRelation T K n) :
    AnnotatedRelation.toComposite (groupedDedup r) =
      let dtmp : Database (T ⊕ K) := [("__tmp", ⟨n + 1, r.toComposite⟩)]
      (Query.Agg (fun (k : Fin n) => k.castLE (by simp)) ![#(Fin.last n)] ![AggFunc.sum]
        (@Query.Rel (T ⊕ K) (n + 1) "__tmp")).evaluate dtmp := by
  rw [← groupByKey_eq_groupedDedup (r := r)]
  exact groupByKey_toComposite_eq_rewritingDedup (r := r)

private lemma diff_present_branch_surface {T K : Type} [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] {n : ℕ}
    (r₁ r₂ : AnnotatedRelation T K n) :
    AnnotatedRelation.toComposite
      ((r₁.filter (fun ta => ta.1 ∈ Multiset.map Prod.fst r₂)).map
        (fun x => (x.1, x.2 - groupByKeyLookup r₂ x.1))) =
    Multiset.map diffProj2
      (Multiset.filter
        (((List.range n).map
          (fun k =>
            @DBFilter.BT (T ⊕ K) (2 * n + 2)
              (#(Fin.ofNat _ k) == #(Fin.ofNat _ (k + n + 1))))).foldr
          (fun t t' => DBFilter.And t t') DBFilter.True).eval
        (Relation.cast (by omega) (r₁.toComposite * (groupedDedup r₂).toComposite))) := by
  rw [diff_present_lookup_to_sum (r₁ := r₁) (r₂ := r₂)]
  exact (diff_present_ra_aux (r₁ := r₁) (r₂ := r₂)).trans
    (congrArg (Multiset.map diffProj2)
      (diffJoinCond2_filter_eq
        (s := Relation.cast (by omega)
          (r₁.toComposite * (groupedDedup r₂).toComposite))).symm)

theorem Query.rewriting_valid
  [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (q: Query T n) (hq: q.noAgg) :
  ∀ (d: AnnotatedDatabase T K), (q.evaluateAnnotated hq d).toComposite = (q.rewriting hq).evaluate d.toComposite := by
  intro d
  induction q with
  | Rel n s =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    match ha: AnnotatedDatabase.find n s d with
    | none =>
      rw[AnnotatedDatabase.find_toComposite_none] at ha
      rw[ha]
      simp[AnnotatedRelation.toComposite]
      rfl
    | some rn =>
      rw[AnnotatedDatabase.find_toComposite_some] at ha
      rw[ha]
  | @Proj m n' ts q ih =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    rw[← ih (noAggProj hq rfl)]
    unfold AnnotatedRelation.toComposite
    erw [Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro t ht
    funext k
    dsimp only [Function.comp]
    by_cases hkn' : k=Fin.last n'
    . simp[hkn']
      simp[Term.eval]
      unfold Query.arity
      have happ : ∀ x : ℕ, Fin.last x = Fin.natAdd x (0 : Fin 1) := by
        intro x
        apply Fin.eq_of_val_eq
        simp
      rw[happ n', happ m]
      unfold AnnotatedTuple.toComposite
      rw[Fin.append_right, Fin.append_right]
    . have hlt := Fin.val_lt_last hkn'
      erw [dif_pos hlt]
      have hcastk : k = (Fin.castAdd 1 (k.castLT hlt): Fin (n'+1)) := by
        apply Fin.eq_of_val_eq
        simp
      rewrite (occs := [1]) [hcastk]
      unfold AnnotatedTuple.toComposite
      rw[Fin.append_left]
      rw[Term.castToAnnotatedTuple_eval]
      rfl
  | Sel φ q' ih =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    rw[← ih (noAggSel hq rfl)]
    unfold AnnotatedRelation.toComposite
    erw[Multiset.filter_map]
    apply congrArg
    apply congrFun
    simp[Function.comp_def]
    unfold AnnotatedTuple.toComposite
    conv =>
      rhs
      congr
      . ext x
        rw[DBFilter.castToAnnotatedTuple_eval φ]
        skip
      . apply φ.evalDecidableAnnotated
  | @Prod n₁ n₂ n hn q₁ q₂ ih₁ ih₂ =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    have heq : (Fin (n₁ + n₂) → T) = (Fin n → T) := by simp[hn]
    rw[Query.rewriting_valid_prod0 hn heq]
    rw[AnnotatedRelation.toComposite_map_product]
    rw[ih₁ (noAggProd hq rfl).left]
    rw[ih₂ (noAggProd hq rfl).right]
    simp
    symm
    apply (Relation.cast_eq _ _ _).mpr
    erw[Multiset.map_map]
    conv_lhs =>
      unfold evaluate
      simp[(·*·)]
      skip
    erw[rewriting_valid_prod1 (rewriting_valid_prod_heqn hn), Multiset.map_map]
    refine Multiset.map_congr rfl ?_
    intro p hp
    funext k
    dsimp only [Function.comp]
    erw[Tuple.cast_get]
    subst hn
    by_cases hlt₁: ↑k < n₁
    . simp[hlt₁]
      simp only[Term.eval]
      unfold Tuple.cast
      simp
      have hksucc : ↑k < n₁+1 := by omega
      erw[rewriting_append_left (hk := by simpa using hksucc)]
      apply congrArg
      refine Fin.eq_of_val_eq ?_
      simp [Fin.val_castLT, Fin.val_castLE]
    . by_cases hlt: ↑k < n₁+n₂
      . simp[hlt₁,hlt]
        simp only[Term.eval]
        unfold Tuple.cast
        simp
        have hk₁₂: (k+1:ℕ)<n₁+n₂+2 := by omega
        erw[rewriting_append_right]
        . apply congrArg
          simp[Nat.mod_eq_of_lt hk₁₂]
          refine Fin.eq_of_val_eq ?_
          have : (k-n₁:ℕ)<n₂+1 := by omega
          simp[Nat.mod_eq_of_lt this]
        . simp[Nat.mod_eq_of_lt hk₁₂,hlt₁]
      . simp[hlt₁,hlt]
        simp only[Term.eval]
        unfold Tuple.cast
        simp
        erw[rewriting_append_left]
        . erw[rewriting_append_right]
          . congr
            . apply congrArg
              apply Fin.eq_of_val_eq
              simp[Fin.castLT]
              omega
            . apply congrArg
              apply Fin.eq_of_val_eq
              simp
          . simp
        . have : n₁ < n₁+n₂+2 := by omega
          simp[Nat.mod_eq_of_lt this]
  | Sum q₁ q₂ ih₁ ih₂ =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    rw[ih₁ (noAggSum hq rfl).left]
    rw[ih₂ (noAggSum hq rfl).right]
  | Dedup q ih =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    rw [groupByKey_toComposite_eq_rewritingDedup (r := q.evaluateAnnotated (noAggDedup hq rfl) d)]
    refine (Query.evaluate.eq_8 _ _ _ _ _ _ _ _).trans ?_
    simp only [ih (noAggDedup hq rfl)]
    repeat' first | erw [Query.evaluate.eq_1] | erw [Query.evaluate.eq_2] | erw [Query.evaluate.eq_6]
    simp only [Database.find, Database.find.f]
    simp only [Matrix.cons_val_fin_one]
    exact
      dedup_rewriting_irrel
        ((q.rewriting (noAggDedup hq rfl)).evaluate d.toComposite)
        _ _ _ _
  | Diff q₁ q₂ ih₁ ih₂ =>
    unfold evaluateAnnotated evaluate rewriting
    simp
    -- Normalize LHS: fold the find?/getD into groupByKeyLookup
    have hlookup : ∀ u,
        (Option.map Prod.snd
          (List.find? (fun x => decide (x.1 = u))
            ↑(groupByKey (q₂.evaluateAnnotated (noAggDiff hq rfl).right d)))).getD 0 =
        groupByKeyLookup (q₂.evaluateAnnotated (noAggDiff hq rfl).right d) u := by
      intro u; rfl
    simp_rw [hlookup]
    -- Normalize: the LHS uses a match but diff_split uses proj notation; they're def-eq
    -- Set up abbreviations for clarity
    set r₁ := q₁.evaluateAnnotated (noAggDiff hq rfl).left d
    set r₂ := q₂.evaluateAnnotated (noAggDiff hq rfl).right d
    -- Normalize match to projection form (def-eq) and apply diff_split
    change AnnotatedRelation.toComposite (r₁.map fun x => (x.1, x.2 - groupByKeyLookup r₂ x.1)) = _
    trans (AnnotatedRelation.toComposite (r₁.filter fun ta => ta.1 ∉ r₂.map Prod.fst) +
           AnnotatedRelation.toComposite ((r₁.filter fun ta => ta.1 ∈ r₂.map Prod.fst).map
             fun x => (x.1, x.2 - groupByKeyLookup r₂ x.1)))
    · exact diff_split r₁ r₂
    · -- Use ih₁ and ih₂ to connect to the rewriting
      have hih₁ := ih₁ (noAggDiff hq rfl).left
      have hih₂ := ih₂ (noAggDiff hq rfl).right
      -- r₁.toComposite = Part1-q'₁.evaluate and r₂.toComposite = Part2-q'₂.evaluate
      congr 1
      · -- Part 1: toComposite of absent-key filter = Part1.evaluate
        repeat' first | erw [Query.evaluate.eq_2] | erw [Query.evaluate.eq_3] | erw [Query.evaluate.eq_4] | erw [Query.evaluate.eq_6] | erw [Query.evaluate.eq_7] | erw [Query.evaluate.eq_8]
        simp only [← hih₁, ← hih₂, Term.eval]
        rw [AnnotatedRelation.toComposite_filter]
        exact diff_absent_branch_surface (r₁ := r₁) (r₂ := r₂)
      · -- Part 2: toComposite of present-key monus = Part2.evaluate
        repeat' first | erw [Query.evaluate.eq_2] | erw [Query.evaluate.eq_3] | erw [Query.evaluate.eq_4] | erw [Query.evaluate.eq_6] | erw [Query.evaluate.eq_7] | erw [Query.evaluate.eq_8]
        simp only [← hih₁, ← hih₂, Term.eval]
        have hpresent := diff_present_branch_surface (r₁ := r₁) (r₂ := r₂)
        simp only [groupedDedup_toComposite_eq_rewritingQuery] at hpresent
        repeat' first | erw [Query.evaluate.eq_8] at hpresent | erw [Query.evaluate.eq_6] at hpresent | erw [Query.evaluate.eq_2] at hpresent | erw [Query.evaluate.eq_1] at hpresent
        simp only [r₁, r₂, Database.find, Database.find.f, Term.eval,
          Matrix.cons_val_fin_one, diffProj2_eq_expanded, and_self, ↓reduceDIte,
          eq_mp_eq_cast, cast_eq] at hpresent
        refine hpresent.trans ?_
        congr 5
        funext t
        congr 1
        funext k
        have hk : k = 0 := Subsingleton.elim _ _
        subst k
        rfl
  | Agg _ _ _ _ => simp[noAgg] at hq
