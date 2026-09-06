import Std.Data.HashMap.Lemmas

import Provenance.AnnotatedDatabase
import Provenance.Query
import Provenance.Util.KeyAccValueList

variable {T: Type} [ValueType T] [AddCommSemigroup T] [Sub T] [Mul T]
variable {K: Type} [SemiringWithMonus K] [DecidableEq K]

def DBFilter.evalDecidableAnnotated (φ : DBFilter T n) :
  DecidablePred (λ (ta: AnnotatedTuple T K n) ↦ φ.eval ta.fst) :=
    λ t => match φ.evalDecidable t.fst with
      | isTrue h  => isTrue (by simp [h])
      | isFalse h => isFalse  (by simp [h])

def groupByKey (m : Multiset (Tuple T n × K)) :=
  m.foldr KeyValueList.addKVFold ⟨[], by simp[KeyValueList]⟩

def groupByKeyLookup [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
    (r : AnnotatedRelation T K n) (u : Tuple T n) : K :=
  (((groupByKey r).val.find? (·.1 = u)).map Prod.snd).getD 0

private theorem groupByKey_find_pairs [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : Multiset (Tuple T n × K)) (u : Tuple T n) :
  (((groupByKey r).val.find? (·.1 = u)).map Prod.snd).getD 0 =
    ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
  induction r using Multiset.induction_on with
  | empty =>
      rfl
  | @cons p r ih =>
      rcases p with ⟨u', α⟩
      by_cases h : u' = u
      · subst h
        unfold groupByKey
        erw [Multiset.foldr_cons]
        have hlookup :
            ((((KeyValueList.addKVFold (u', α)
                (Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r)).1).find?
                (·.1 = u')).map Prod.snd).getD 0 =
              α + ((((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r)).1.find?
                (·.1 = u')).map Prod.snd).getD 0 := by
          simpa [KeyValueList.addKVFold] using
            (KeyValueList.addKV_find_same
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).1)
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).2)
              u' α)
        rw [hlookup]
        have ih' :
            ((((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r)).1.find?
                (·.1 = u')).map Prod.snd).getD 0 =
              (Multiset.map Prod.snd (Multiset.filter (fun t => t.1 = u') r)).sum := by
          simp only [groupByKey] at ih
          exact ih
        rw [ih']
        rw [Multiset.filter_cons_of_pos _ (by rfl)]
        exact (Multiset.sum_cons α _).symm.trans
          (congrArg Multiset.sum
            (@Multiset.map_cons (Tuple T n × K) K Prod.snd (u', α) _).symm)
      · unfold groupByKey
        erw [Multiset.foldr_cons]
        have hlookup :
            ((((KeyValueList.addKVFold (u', α)
                (Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r)).1).find?
                (·.1 = u)).map Prod.snd).getD 0 =
              ((((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r)).1.find?
                (·.1 = u)).map Prod.snd).getD 0 := by
          simpa [KeyValueList.addKVFold] using
            (KeyValueList.addKV_find_ne
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).1)
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).2)
              u' u α (by simpa [eq_comm] using h))
        rw [hlookup]
        have ih' :
            ((((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r)).1.find?
                (·.1 = u)).map Prod.snd).getD 0 =
              (Multiset.map Prod.snd (Multiset.filter (fun t => t.1 = u) r)).sum := by
          simp only [groupByKey] at ih
          exact ih
        rw [ih']
        simp [h]


theorem groupByKey_find [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : AnnotatedRelation T K n) (u : Tuple T n) :
  (((groupByKey r).val.find? (·.1 = u)).map Prod.snd).getD 0 =
    ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
  exact groupByKey_find_pairs r u

theorem groupByKeyLookup_eq_sum [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
    (r : AnnotatedRelation T K n) (u : Tuple T n) :
    groupByKeyLookup r u = ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
  simpa [groupByKeyLookup] using groupByKey_find (r := r) u

theorem groupByKeyLookup_eq_zero_of_not_mem_key [ValueType T] [SemiringWithMonus K] [DecidableEq K]
    [HasAltLinearOrder K] (r : AnnotatedRelation T K n) (u : Tuple T n)
    (hu : u ∉ r.map Prod.fst) :
    groupByKeyLookup r u = 0 := by
  rw [groupByKeyLookup_eq_sum]
  have hfilter : Multiset.filter (fun t => t.1 = u) r = 0 := by
    apply Multiset.eq_zero_iff_forall_notMem.2
    intro x hx
    have hx' := (Multiset.mem_filter.mp hx).1
    have hxu : x.1 = u := (Multiset.mem_filter.mp hx).2
    exact hu (by simpa [hxu] using (Multiset.mem_map_of_mem Prod.fst hx'))
  rw [hfilter]
  rfl

def groupedDedup [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : AnnotatedRelation T K n) : AnnotatedRelation T K n :=
  (r.map Prod.fst).dedup.map (fun u ↦ ⟨u, ((r.filter (fun t => t.1 = u)).map Prod.snd).sum⟩)

theorem groupByKey_mem_key_iff [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : AnnotatedRelation T K n) (u : Tuple T n) :
  (∃ β, (u, β) ∈ (groupByKey r).val) ↔ u ∈ r.map Prod.fst := by
  induction r using Multiset.induction_on with
  | empty =>
      constructor
      · rintro ⟨x, hx⟩
        exact (List.not_mem_nil hx).elim
      · intro hx
        rcases Multiset.mem_map.mp hx with ⟨y, hy, -⟩
        exact (List.not_mem_nil hy).elim
  | @cons p r ih =>
      rcases p with ⟨u', α⟩
      by_cases h : u = u'
      · subst h
        unfold groupByKey
        erw [Multiset.foldr_cons]
        constructor
        · intro _
          exact (@Multiset.map_cons (AnnotatedTuple T K n) (Tuple T n) Prod.fst (u, α) r) ▸
            Multiset.mem_cons_self u _
        · intro _
          rcases KeyValueList.addKV_mem
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).1)
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).2)
              u α with ⟨β, hβ⟩
          exact ⟨β, hβ⟩
      · unfold groupByKey
        erw [Multiset.foldr_cons]
        constructor
        · rintro ⟨β, hβ⟩
          have hspec :=
            KeyValueList.addKV_spec_not_key
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).1)
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).2)
              u' α (u, β) (by simpa [Prod.mk.eta, eq_comm] using h)
          have hβold :
              (u, β) ∈ (Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).1 := by
            exact hspec.1 hβ
          exact (@Multiset.map_cons (AnnotatedTuple T K n) (Tuple T n) Prod.fst (u', α) r) ▸
            Multiset.mem_cons_of_mem (ih.mp ⟨β, hβold⟩)
        · intro hu
          have hu' : u ∈ r.map Prod.fst := by
            have hu2 : u ∈ u' ::ₘ Multiset.map Prod.fst r :=
              (@Multiset.map_cons (AnnotatedTuple T K n) (Tuple T n) Prod.fst (u', α) r) ▸ hu
            rcases Multiset.mem_cons.mp hu2 with heq | hmem
            · exact absurd heq h
            · exact hmem
          rcases (ih.mpr hu') with ⟨β, hβ⟩
          have hspec :=
            KeyValueList.addKV_spec_not_key
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).1)
              ((Multiset.foldr KeyValueList.addKVFold ⟨[], True.intro⟩ r).2)
              u' α (u, β) (by simpa [Prod.mk.eta, eq_comm] using h)
          refine ⟨β, ?_⟩
          exact hspec.2 hβ

theorem groupByKey_mem_iff [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : AnnotatedRelation T K n) (u : Tuple T n) (β : K) :
  (u, β) ∈ (groupByKey r).val ↔
    u ∈ r.map Prod.fst ∧ β = ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
  constructor
  · intro hβ
    constructor
    · exact (groupByKey_mem_key_iff (r := r) u).mp ⟨β, hβ⟩
    · cases hfind : ((groupByKey r).val.find? (·.1 = u)) with
      | none =>
          have hnone := (List.find?_eq_none).1 hfind
          have := hnone (u, β) hβ
          simp at this
      | some p =>
          have hp_mem : p ∈ (groupByKey r).val := List.mem_of_find?_eq_some hfind
          have hp_key : p.1 = u := by
            have htrue : decide (p.1 = u) = true := by
              simpa using List.find?_some hfind
            exact of_decide_eq_true htrue
          have hp_eq : p.2 = β := by
            have := KeyValueList.functional ((groupByKey r).val) (groupByKey r).property p hp_mem (u, β) hβ hp_key
            simpa using this
          have hsum := groupByKey_find (r := r) u
          cases p with
          | mk u0 β0 =>
              simp at hp_key hp_eq
              simpa [hfind, hp_key, hp_eq] using hsum
  · rintro ⟨hu, hβsum⟩
    rcases (groupByKey_mem_key_iff (r := r) u).mpr hu with ⟨β', hβ'⟩
    cases hfind : ((groupByKey r).val.find? (·.1 = u)) with
    | none =>
        have hnone := (List.find?_eq_none).1 hfind
        have := hnone (u, β') hβ'
        simp at this
    | some p =>
        have hp_mem : p ∈ (groupByKey r).val := List.mem_of_find?_eq_some hfind
        have hp_key : p.1 = u := by
          have htrue : decide (p.1 = u) = true := by
            simpa using List.find?_some hfind
          exact of_decide_eq_true htrue
        have hp_eq : p.2 = β' := by
          have := KeyValueList.functional ((groupByKey r).val) (groupByKey r).property p hp_mem (u, β') hβ' hp_key
          simpa using this
        have hβ'sum : β' = ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
          cases p with
          | mk u0 β0 =>
              simp at hp_key hp_eq
              simpa [hfind, hp_key, hp_eq] using groupByKey_find (r := r) u
        have hβeq : β = β' := by
          rw [hβsum, hβ'sum]
        rw [hβeq]
        exact hβ'

theorem groupByKey_eq_groupedDedup [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
  (r : AnnotatedRelation T K n) :
  Multiset.ofList ((groupByKey r).val) = groupedDedup r := by
  refine (@Multiset.ext (Tuple T n × K) _ _ _).mpr ?_
  intro x
  rcases x with ⟨u, β⟩
  let s : Multiset (Tuple T n × K) := groupedDedup r
  have hnodupL : Multiset.Nodup (Multiset.ofList ((groupByKey r).val)) := by
    simpa using (Multiset.coe_nodup.2 (KeyValueList.nodup ((groupByKey r).val) (groupByKey r).property))
  have hnodupR : Multiset.Nodup s := by
    dsimp [s, groupedDedup]
    exact (Multiset.nodup_dedup (r.map Prod.fst)).map (by
      intro u₁ u₂ hEq
      exact congrArg Prod.fst hEq)
  rw [Multiset.count_eq_of_nodup hnodupL, Multiset.count_eq_of_nodup hnodupR]
  have hleft :
      (u, β) ∈ Multiset.ofList ((groupByKey r).val) ↔
        u ∈ r.map Prod.fst ∧ β = ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
    simpa using groupByKey_mem_iff (r := r) u β
  have hright :
      ((u, β) : Tuple T n × K) ∈ s ↔
        u ∈ r.map Prod.fst ∧ β = ((r.filter (fun t => t.1 = u)).map Prod.snd).sum := by
    dsimp [s]
    unfold groupedDedup
    constructor
    · intro hβ
      rcases (Multiset.mem_map.mp hβ) with ⟨u', hu', hu'eq⟩
      have hu'dedup : u' ∈ (r.map Prod.fst).dedup := hu'
      have hu' : u' ∈ r.map Prod.fst := by
        simpa using (Multiset.mem_dedup.mp hu'dedup)
      have huu' : u = u' := by
        simpa using congrArg Prod.fst hu'eq.symm
      subst huu'
      constructor
      · exact hu'
      · simpa using congrArg Prod.snd hu'eq.symm
    · rintro ⟨hu, hβsum⟩
      have hu' : u ∈ (r.map Prod.fst).dedup := by
        exact Multiset.mem_dedup.mpr hu
      have hmem :
          ((u, ((r.filter (fun t => t.1 = u)).map Prod.snd).sum) : Tuple T n × K) ∈ s := by
        dsimp [s]
        unfold groupedDedup
        exact Multiset.mem_map_of_mem _ hu'
      subst β
      exact hmem
  by_cases hxL : (u, β) ∈ Multiset.ofList ((groupByKey r).val)
  · have hxR : ((u, β) : Tuple T n × K) ∈ s := by
      exact hright.mpr (hleft.mp hxL)
    simp [hxL, hxR]
  · have hxR : ¬ ((u, β) : Tuple T n × K) ∈ s := by
      intro hxR
      exact hxL (hleft.mpr (hright.mp hxR))
    simp [hxL, hxR]

theorem groupedDedup_lastCoordinate_eq_rewritingDedup [ValueType T] [SemiringWithMonus K]
    [DecidableEq K] [HasAltLinearOrder K] (r : Multiset (Tuple T n × K)) (x : Tuple T n) :
  Sum.inr (Multiset.map Prod.snd (Multiset.filter (fun t ↦ t.1 = x) r)).sum =
    Multiset.fold addFn 0
      (Multiset.map (fun x ↦ x (Fin.last n))
        (Multiset.filter (fun x_1 ↦ ∀ (k' : Fin n), x_1 (Fin.castLE (by simp) k') = Sum.inl (x k'))
          (Multiset.map (fun x ↦ Fin.append (fun k ↦ Sum.inl (x.1 k)) ![Sum.inr x.2]) r))) := by
  have tuple_eq_iff_forall (u v : Tuple T n) : (∀ k, u k = v k) ↔ u = v := by
    constructor
    · intro h
      funext k
      exact h k
    · intro h
      subst h
      intro k
      rfl
  induction r using Multiset.induction_on with
  | empty =>
      simp
      rfl
  | @cons p r ih =>
      rcases p with ⟨u, α⟩
      rw [Multiset.map_cons]
      erw [Multiset.filter_cons, Multiset.filter_cons]
      by_cases hux : u = x
      · have hpred :
            ∀ (k' : Fin n),
              (Fin.append (fun k => Sum.inl (u k)) ![Sum.inr α]) (Fin.castLE (by simp) k') = Sum.inl (x k') := by
          intro k'
          simp [hux]
        simp [hpred, hux]
        have hlast : Fin.append (fun k => Sum.inl (x k)) ![Sum.inr α] (Fin.last n) = Sum.inr α := by
          change Fin.addCases (fun k => Sum.inl (x k)) ![Sum.inr α] (Fin.last n) = Sum.inr α
          simp [Fin.addCases, Fin.last]
        rw [hlast, ← ih]
        rfl
      · simp [hux, tuple_eq_iff_forall u x, ih]

theorem groupByKey_toComposite_eq_rewritingDedup [ValueType T] [SemiringWithMonus K] [DecidableEq K]
    [HasAltLinearOrder K] (r : AnnotatedRelation T K n) :
  AnnotatedRelation.toComposite (Multiset.ofList ((groupByKey r).val)) =
    let d : Database (T ⊕ K) := [("__tmp", ⟨n + 1, r.toComposite⟩)]
    (Query.Agg (fun (k : Fin n) => k.castLE (by simp)) ![#(Fin.last n)] ![AggFunc.sum]
      (@Query.Rel (T ⊕ K) (n + 1) "__tmp")).evaluate d := by
  have aggregate := Query.evaluate.eq_8
    [("__tmp", ⟨n + 1, r.toComposite⟩)] (n + 1) n 1
    (fun (k : Fin n) => k.castLE (Nat.le_succ n))
    ![#(Fin.last n)] ![AggFunc.sum] (@Query.Rel (T ⊕ K) (n + 1) "__tmp")
  refine Eq.trans ?_ aggregate.symm
  erw [groupByKey_eq_groupedDedup]
  simp [Query.evaluate, AnnotatedRelation.toComposite, groupedDedup, Database.find, Database.find.f,
    Term.eval, Fin.append]
  let keyEmbed : Tuple T n → Tuple (T ⊕ K) n := fun x k => Sum.inl (x k)
  let projKey : AnnotatedTuple T K n → Tuple (T ⊕ K) n := fun x k =>
    x.toComposite (Fin.castLE (by simp) k)
  let leftBase : Multiset (Tuple T n) := (Multiset.map Prod.fst r).dedup
  have keyEmbed_injective : Function.Injective keyEmbed := by
    intro x y hxy
    funext k
    have := congrFun hxy k
    simpa [keyEmbed] using this
  have hproj : Multiset.map projKey r = Multiset.map keyEmbed (Multiset.map Prod.fst r) := by
    refine Eq.trans ?_ (Multiset.map_map _ _ _).symm
    refine Multiset.map_congr rfl ?_
    intro x hx
    funext k
    exact AnnotatedTuple.toComposite_key x k
  have hbase : (Multiset.map projKey r).dedup = Multiset.map keyEmbed leftBase := by
    dsimp [leftBase]
    rw [hproj, Multiset.dedup_map_of_injective keyEmbed_injective]
  let database : Database (T ⊕ K) := [("__tmp", ⟨n + 1, r.toComposite⟩)]
  let relation : Query (T ⊕ K) (n + 1) := .Rel (n + 1) "__tmp"
  let projection : Tuple (Term (T ⊕ K) (n + 1)) n :=
    fun k => #(k.castLE (Nat.le_succ n))
  have relationValue : relation.evaluate database = r.toComposite := by
    refine (Query.evaluate.eq_1 database "__tmp").trans ?_
    simp [database, Database.find, Database.find.f]
  have projectionValue : (Query.Proj projection relation).evaluate database =
      Multiset.map projKey r := by
    refine (Query.evaluate.eq_2 database (n + 1) relation projection).trans ?_
    refine (congrArg (Multiset.map (fun t k => (projection k).eval t)) relationValue).trans ?_
    exact Multiset.map_map _ _ _
  have dedupValue : (Query.Dedup (Query.Proj projection relation)).evaluate database =
      (Multiset.map projKey r).dedup :=
    (Query.evaluate.eq_6 database _).trans (congrArg Multiset.dedup projectionValue)
  erw [relationValue, dedupValue]
  rw [hbase]
  show _ = Multiset.map _ (Multiset.map keyEmbed ((Multiset.map Prod.fst r).dedup))
  erw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro x hx
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro i
    dsimp only [Function.comp, AnnotatedTuple.toComposite]
    refine (Fin.append_left _ _ i).trans ?_
    exact (Fin.addCases_left (motive := fun _ => T ⊕ K)
      (left := keyEmbed x) i).symm
  · intro i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [keyEmbed, AggFunc.eval, AnnotatedTuple.toComposite, Function.comp,
      Fin.append_right, Fin.addCases_right, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    have coordinates := groupedDedup_lastCoordinate_eq_rewritingDedup (r := r) x
    refine coordinates.trans ?_
    congr 3

theorem diff_split [ValueType T] [SemiringWithMonus K] [DecidableEq K] [HasAltLinearOrder K]
    (r₁ r₂ : AnnotatedRelation T K n) :
    AnnotatedRelation.toComposite (r₁.map fun x => (x.1, x.2 - groupByKeyLookup r₂ x.1)) =
    AnnotatedRelation.toComposite (r₁.filter fun ta => ta.1 ∉ r₂.map Prod.fst) +
    AnnotatedRelation.toComposite ((r₁.filter fun ta => ta.1 ∈ r₂.map Prod.fst).map
      fun x => (x.1, x.2 - groupByKeyLookup r₂ x.1)) := by
  classical
  have splitMap {A : Type} (p : A → Prop) [DecidablePred p]
      (f : A → A) (fixed : ∀ x, ¬p x → f x = x) (s : Multiset A) :
      s.map f = s.filter (fun x => ¬p x) + (s.filter p).map f := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons x s ih =>
      by_cases hx : p x
      · simp [hx, ih]
      · simp [hx, fixed x hx, ih]
  have splitRelation := splitMap
    (fun (x : AnnotatedTuple T K n) => x.1 ∈ r₂.map Prod.fst)
    (fun (x : AnnotatedTuple T K n) => (x.1, x.2 - groupByKeyLookup r₂ x.1))
    (fun x absent => by
      have zero := groupByKeyLookup_eq_zero_of_not_mem_key r₂ x.1 absent
      exact Prod.ext rfl (by rw [zero, monus_zero])) r₁
  exact (congrArg AnnotatedRelation.toComposite splitRelation).trans
    (AnnotatedRelation.toComposite_add _ _)

def Query.evaluateAnnotated (q: Query T n) (hq: q.noAgg) (d: AnnotatedDatabase T K) : AnnotatedRelation T K n := match q with
| Rel   n  s  =>
  match h : d.find n s with
  | none => (∅: Multiset (AnnotatedTuple T K n))
  | some rn => rn
| @Proj _ n m ts q' =>
  let r := evaluateAnnotated q' (noAggProj hq rfl) d
  r.map (λ t ↦ ⟨λ k ↦ (ts k).eval t.fst, t.snd⟩)
| Sel   φ  q  =>
  let r := evaluateAnnotated q (noAggSel hq rfl) d
  @Multiset.filter _ (λ ta ↦ φ.eval ta.fst) φ.evalDecidableAnnotated r
| @Prod _ n₁ n₂ n hn q₁ q₂ =>
  let r₁ := evaluateAnnotated q₁ (noAggProd hq rfl).left d
  let r₂ := evaluateAnnotated q₂ (noAggProd hq rfl).right d
  Multiset.map (λ (x,y) ↦ ⟨
    Eq.mp (by simp[hn]; rfl)
    (Fin.append x.fst y.fst),
    x.snd*y.snd
  ⟩) (Multiset.product r₁ r₂)
| Sum   q₁ q₂ =>
  let r₁ := evaluateAnnotated q₁ (noAggSum hq rfl).left d
  let r₂ := evaluateAnnotated q₂ (noAggSum hq rfl).right d
  r₁+r₂
| Dedup q     =>
  let r := evaluateAnnotated q (noAggDedup hq rfl) d
  Multiset.ofList ((groupByKey r).val)
| Diff  q₁ q₂ =>
  let r₁ := evaluateAnnotated q₁ (noAggDiff hq rfl).left d
  let r₂ := evaluateAnnotated q₂ (noAggDiff hq rfl).right d
  let grouped₂ := groupByKey r₂
  r₁.map
    λ (u,α) ↦ ⟨u, α - (((grouped₂.val.find? (·.1=u)).map Prod.snd).getD 0)⟩
| Agg _ _ _ _ => False.elim (by
  simp[noAgg] at hq
)
