import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Multiset.MapFold

import Provenance.Database
import Provenance.SemiringWithMonus

variable {T: Type} [ValueType T]
variable {K: Type} [Zero K]

abbrev AnnotatedTuple (T K) (n: ℕ) := Tuple T n ×ₗ K

instance [LinearOrder K] : LinearOrder (AnnotatedTuple T K n) := inferInstance

instance [ToString T] [ToString K] : ToString (AnnotatedTuple T K n)
where
  toString t :=
    "(" ++ String.intercalate ", " (List.ofFn (fun i => toString (t.fst i)))
        ++ ";" ++ (toString t.snd) ++ ")"

instance : Zero (AnnotatedTuple T K n) := ⟨0,0⟩

def AnnotatedRelation (T K) (arity: ℕ) := Multiset (AnnotatedTuple T K arity)

def AnnotatedRelation.cast (heq : n=m) (r: AnnotatedRelation T K n): AnnotatedRelation T K m := by
  subst heq
  exact r

instance [ToString T] [ToString K] [LinearOrder K] : ToString (AnnotatedRelation T K n) where
  toString r :=
    String.intercalate "\n" ((r.foldr sortedInsert ⟨[],by simp⟩).val.map toString) ++ "\n"

def Relation.annotate (f: Tuple T n → K) (r: Relation T n) :
  AnnotatedRelation T K n :=
    r.map (λ t ↦ ⟨t, f t⟩)

instance : Add (AnnotatedRelation T K arity) := inferInstanceAs (Add (Multiset (AnnotatedTuple T K arity)))

instance : Zero (AnnotatedRelation T K n) where zero := (∅: Multiset (AnnotatedTuple T K n))
instance : Zero ((n : ℕ) × AnnotatedRelation T K n) where zero := ⟨0,(∅: Multiset (AnnotatedTuple T K 0))⟩

def AnnotatedDatabase (T K) := List (String × Σ n, AnnotatedRelation T K n)

def AnnotatedDatabase.find (n: ℕ) (s: String) (d: AnnotatedDatabase T K) : Option (AnnotatedRelation T K n) :=
  let rec f
  | [] => none
  | (s',rn)::tl => if h: n = rn.fst ∧ s =s' then some (Eq.mp (by rw[h.left]) rn.snd) else f tl
  f d

def AnnotatedTuple.toComposite (p: AnnotatedTuple T K n) : Tuple (T ⊕ K) (n + 1) :=
  Fin.append (λ k: Fin n ↦ Sum.inl (p.fst k)) ![Sum.inr p.snd]

def Tuple.fromComposite (t: Tuple (T⊕K) (n+1)) : AnnotatedTuple T K n :=
  (
    λ (k: Fin n) ↦ match t (k.castLE (by simp)) with | Sum.inl x => x | Sum.inr _ => 0,
                   match t (Fin.last n)         with | Sum.inl _ => 0 | Sum.inr x => x
  )

def AnnotatedRelation.toComposite (ar: AnnotatedRelation T K n):
  Relation (T⊕K) (n+1) :=
  ar.map λ p ↦ p.toComposite

/-- fromComposite is a left inverse of toComposite -/
theorem Tuple.fromComposite_toComposite [Zero K] (ta : AnnotatedTuple T K n) :
    Tuple.fromComposite (AnnotatedTuple.toComposite ta) = ta := by
  apply Prod.ext
  · funext k
    simp only [Tuple.fromComposite, AnnotatedTuple.toComposite, Fin.append, Fin.addCases]
    have hlt : (Fin.castLE (Nat.le_succ n) k).val < n := k.isLt
    simp only [dif_pos hlt]
    congr 1
  · simp [Tuple.fromComposite, AnnotatedTuple.toComposite, Fin.append, Fin.addCases, Fin.last]

/-- toComposite preserves key: projecting first n coords recovers the original tuple key -/
theorem AnnotatedTuple.toComposite_key [Zero K] (ta : AnnotatedTuple T K n) (k : Fin n) :
    ta.toComposite (k.castLE (Nat.le_succ n)) = Sum.inl (ta.fst k) := by
  simp only [AnnotatedTuple.toComposite, Fin.append, Fin.addCases]
  have hlt : (Fin.castLE (Nat.le_succ n) k).val < n := k.isLt
  simp only [dif_pos hlt]
  congr 1

/-- toComposite_filter: filtering commutes with toComposite -/
theorem AnnotatedRelation.toComposite_filter [Zero K] (r : AnnotatedRelation T K n)
    (P : AnnotatedTuple T K n → Prop) [DecidablePred P]
    [inst : DecidablePred (fun t : Tuple (T⊕K) (n+1) => P (Tuple.fromComposite t))] :
    AnnotatedRelation.toComposite (r.filter P) = r.toComposite.filter (fun t => P (Tuple.fromComposite t)) := by
  classical
  refine Eq.trans ?_ (Multiset.filter_map
    (p := fun t : Tuple (T ⊕ K) (n + 1) => P (Tuple.fromComposite t))
    (fun t : AnnotatedTuple T K n => t.toComposite) r).symm
  apply congrArg (Multiset.map (fun t : AnnotatedTuple T K n => t.toComposite))
  exact @Multiset.filter_congr _ _ _ _ (fun a => inst _) _ (fun tuple _ =>
    Iff.of_eq (congrArg P (Tuple.fromComposite_toComposite tuple)).symm)

@[simp]
theorem AnnotatedRelation.toComposite_add {T: Type} {K: Type} (ar₁ ar₂: AnnotatedRelation T K n):
   (ar₁ + ar₂).toComposite = ar₁.toComposite + ar₂.toComposite := by
    simp only [toComposite]
    exact Multiset.map_add _ _ _

def AnnotatedDatabase.toComposite (d: AnnotatedDatabase T K): Database (T⊕K) :=
  d.map λ (s, ⟨n',r⟩) ↦ (s, ⟨n'+1,r.toComposite⟩)

theorem AnnotatedDatabase.find_toComposite_none {T: Type} {K: Type} (n: ℕ) (s: String) (d: AnnotatedDatabase T K):
  d.find n s = none ↔ d.toComposite.find (n+1) s = none := by
    induction d with
    | nil => simp only [find, find.f, Database.find, Database.find.f, toComposite, List.map_nil]
    | cons hd tl ih =>
      simp only [find, find.f, Database.find, Database.find.f, toComposite, List.map_cons, List.map_nil]
      by_cases hhd: n=hd.snd.fst ∧ s=hd.fst
      . simp[hhd]
      . simp[hhd]
        exact ih

theorem AnnotatedDatabase.find_toComposite_some {T: Type} {K: Type} (n: ℕ) (s: String) (d: AnnotatedDatabase T K):
  ∀ r: AnnotatedRelation T K n, d.find n s = some r ↔ d.toComposite.find (n+1) s = some r.toComposite := by
    induction d with
    | nil =>
      simp only [find, find.f, Database.find, Database.find.f, toComposite, List.map_cons, List.map_nil]
      simp
    | cons hd tl ih =>
      simp only [find, find.f, Database.find, Database.find.f, toComposite, List.map_cons, List.map_nil]
      by_cases hhd: n=hd.snd.fst ∧ s=hd.fst
      . simp[hhd]
        intro rn
        unfold AnnotatedRelation.toComposite
        have := hhd.left
        subst n
        apply Iff.intro
        . intro h
          have : hd.snd.snd = Eq.mp (by rw[hhd.left]) rn := by
            exact h
          rw[this]
          rfl
        . intro h
          let f := fun (p: Tuple T hd.2.1 × K) ↦ Fin.append (fun k ↦ Sum.inl (p.1 k)) ![Sum.inr p.2]
          have hf : Function.Injective f := by
            intro a b hf
            unfold f at hf
            unfold Fin.append Fin.addCases at hf
            simp at hf
            have h1 : ∀ (i: Fin hd.snd.fst), a.1 i = b.1 i := by
              intro i
              have hfi := congrFun hf (i.castLE (by simp))
              simp at hfi
              assumption
            have h2 : a.2=b.2 := by
              have := congrFun hf (Fin.last hd.snd.fst)
              simp at this
              assumption
            exact Prod.ext (funext h1) h2
          have map_eq : Multiset.map (f) hd.2.2 = Multiset.map (f) rn := h
          exact (Multiset.map_eq_map hf).mp map_eq
      . simp[hhd]
        exact ih

lemma AnnotatedTuple.toComposite_join {K: Type} {T: Type}
  [ValueType T] [HasAltLinearOrder K] [SemiringWithMonus K]
    (ta₁: AnnotatedTuple T K n₁)
    (ta₂: AnnotatedTuple T K n₂):
  AnnotatedTuple.toComposite (Fin.append ta₁.1 ta₂.1, ta₁.2 * ta₂.2) = fun (k: Fin (n₁+n₂+1)) ↦
    if h: ↑k < n₁ then ta₁.toComposite (k.castLT (Nat.lt_add_right 1 h))
    else if ↑k < n₁ + n₂ then ta₂.toComposite (@Fin.ofNat (n₂+1) _ (k.toNat - n₁))
    else ta₁.toComposite (Fin.last n₁) * ta₂.toComposite (Fin.last n₂) := by
    unfold AnnotatedTuple.toComposite
    funext k
    by_cases hlt₁₂: ↑k<n₁+n₂
    . simp[Fin.append,Fin.addCases,hlt₁₂]
      by_cases hlt₁: ↑k<n₁
      . simp[hlt₁]
        apply congrArg
        apply Fin.eq_of_val_eq
        simp
      . simp[hlt₁]
        have h: (↑k-n₁)%(n₂+1) = ↑k-n₁ := by
          refine Nat.mod_eq_of_lt ?_
          omega
        have h': ↑k-n₁<n₂ := by omega
        simp[h,h']
        apply congrArg
        apply Fin.eq_of_val_eq
        simp[h]
    . simp[Fin.append,Fin.addCases,hlt₁₂]
      have : ¬↑k<n₁ := by omega
      simp[this]
      simp[(·*·),Mul.mul]

lemma eq_imp_eq_equiv_eq:
  y=z → (x=y ↔ x=z) := by
    intro heq
    subst heq
    tauto

theorem AnnotatedRelation.toComposite_map_product {K: Type} {T: Type}
  [ValueType T] [HasAltLinearOrder K] [SemiringWithMonus K]
  (ar₁: AnnotatedRelation T K n₁) (ar₂: AnnotatedRelation T K n₂) :
  AnnotatedRelation.toComposite (
    Multiset.map (fun x ↦ ((Fin.append x.1.1 x.2.1), x.1.2 * x.2.2)) (Multiset.product ar₁ ar₂)) =
  Multiset.map
    (fun x ↦ fun (k: Fin (n₁+n₂+1)) ↦
      if h: ↑k<n₁ then x.1 (k.castLT (Nat.lt_add_right 1 h))
      else if ↑k<n₁+n₂ then x.2 (@Fin.ofNat (n₂+1) _ (k.toNat - n₁))
      else (x.1 (Fin.last n₁) * x.2 (Fin.last n₂)))
    (Multiset.product ar₁.toComposite ar₂.toComposite) := by
  have mapProduct {A B C D E F : Type}
      (combine : A → B → C) (left : A → D) (right : B → E)
      (result : C → F) (combine' : D → E → F)
      (commutes : ∀ a b, result (combine a b) = combine' (left a) (right b))
      (as : Multiset A) (bs : Multiset B) :
      (as.product bs).map (fun pair => result (combine pair.1 pair.2)) =
        ((as.map left).product (bs.map right)).map
          (fun pair => combine' pair.1 pair.2) := by
    simp only [Multiset.product, Multiset.map_bind, Multiset.bind_map,
      Multiset.map_map, Function.comp_def]
    apply Multiset.bind_congr
    intro a _
    apply Multiset.map_congr rfl
    intro b _
    exact commutes a b
  have transport := mapProduct
    (fun (x : AnnotatedTuple T K n₁) (y : AnnotatedTuple T K n₂) =>
      ((Fin.append x.1 y.1), x.2 * y.2))
    AnnotatedTuple.toComposite AnnotatedTuple.toComposite
    AnnotatedTuple.toComposite
    (fun x y (k : Fin (n₁ + n₂ + 1)) =>
      if h : ↑k < n₁ then x (k.castLT (Nat.lt_add_right 1 h))
      else if ↑k < n₁ + n₂ then y (@Fin.ofNat (n₂ + 1) _ (k.toNat - n₁))
      else x (Fin.last n₁) * y (Fin.last n₂))
    (fun x y => AnnotatedTuple.toComposite_join x y) ar₁ ar₂
  exact (Multiset.map_map _ _ _).trans transport

theorem AnnotatedRelation.cast_toComposite {T: Type} {K: Type}
  (ar: AnnotatedRelation T K n) (h': n+1=m+1) (h: n = m) :
  ar.toComposite.cast h' = (ar.cast h).toComposite := by
  subst h
  congr
