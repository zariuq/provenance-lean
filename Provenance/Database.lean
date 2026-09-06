import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind

import Provenance.Util.ValueType

variable {T: Type} [ValueType T]

def Tuple (T : Type) (n: ℕ) := Fin n → T

def Tuple.repr [Repr T] (t: Tuple T n) (_: ℕ) : Std.Format :=
  let elems := (List.finRange n).map (fun (i: Fin n) => reprArg (t i))
  Std.Format.bracket "[" (Std.Format.joinSep elems ", ") "]"

def Tuple.cast (heq : n=m) (t: Tuple T n): Tuple T m := by
  subst heq
  exact t

theorem Tuple.apply_cast {T: Type} (heq: n=m) (f: Tuple T m → α) (t: Tuple T n) :
  f (t.cast heq) = (@_root_.cast (Tuple T m → α) (Tuple T n → α) (by simp[heq]) f) t := by
  subst heq
  rfl

theorem Tuple.cast_get {T: Type} (heq: n=m) (t: Tuple T n) (k: Fin m) :
  t.cast heq k = t (k.cast (Eq.symm heq)) := by
    subst heq
    rfl

instance [DecidableEq T] : DecidableEq (Tuple T n) :=
  inferInstanceAs (DecidableEq (Fin n → T))

instance [Repr α] : Repr (Tuple α n) := ⟨Tuple.repr⟩

instance : Zero (Tuple T n) := ⟨λ _ ↦ 0⟩

instance : LT (Tuple T n) := ⟨λ a b ↦ ∃ i : Fin n, (∀ j, j < i → a j = b j) ∧ a i < b i⟩
instance : LE (Tuple T n) := ⟨λ a b ↦ a < b ∨ a = b⟩

instance [ToString T] : ToString (Tuple T n) where
  toString t :=
    "(" ++ String.intercalate ", " (List.ofFn (fun i => toString (t i))) ++ ")"

instance : DecidableRel (λ (t₁ t₂: Tuple T n) => t₁ = t₂) :=
  inferInstanceAs (DecidableEq (Fin n → T))

instance : DecidableRel (λ (t₁ t₂: Tuple T n) => t₁ < t₂) := by
  intro f g
  change Fin n → T at f g
  change Decidable (∃ i : Fin n, (∀ j, j < i → f j = g j) ∧ f i < g i)
  infer_instance

instance : LinearOrder (Tuple T n) where
  le_refl := by simp[(· ≤ ·)]

  le_antisymm := by
    simp[(· ≤ ·)]
    intro a b hab hba
    cases hab with
    | inl hab' =>
      cases hba with
      | inl hba' =>
        simp only[(· < ·)] at *
        rcases hab' with ⟨iab,hiab⟩
        rcases hba' with ⟨iba,hiba⟩
        by_cases h : iab=iba
        . rw[h] at hiab
          have := lt_trans hiab.right hiba.right
          have := lt_asymm (lt_trans hiab.right hiba.right)
          contradiction
        . by_cases h' : iab<iba
          . have heq := hiba.left iab h'
            have := hiab.right
            rw[heq] at this
            have := lt_asymm this
            contradiction
          . have h'' : iba<iab := by
              refine lt_iff_le_and_ne.mpr ?_
              constructor
              . exact le_of_not_gt h'
              . exact fun a ↦ h (id (Eq.symm a))
            have heq := hiab.left iba h''
            have := hiba.right
            rw[heq] at this
            have := lt_asymm this
            contradiction
      | inr hba' => exact Eq.symm hba'
    | inr hab' => exact hab'

  le_trans := by
    intro a b c
    simp only[(· ≤ ·),(· < ·)]
    intro hab hbc
    cases hab with
    | inl habl =>
      cases hbc with
      | inl hbcl =>
        left
        rcases habl with ⟨iab,hiab⟩
        rcases hbcl with ⟨ibc,hibc⟩
        let i := min iab ibc
        use i
        have h : ∀ (j : Fin n), j < i → a j = c j := by
          intro j hj
          have hx := hiab.left
          have hy := hibc.left
          specialize hx j (lt_min_iff.mp hj).left
          specialize hy j (lt_min_iff.mp hj).right
          rw[hy] at hx; exact hx
        use h
        by_cases heq : iab = i
        . by_cases heq' : ibc = i
          . rw[heq] at hiab
            rw[heq'] at hibc
            exact lt_trans hiab.right hibc.right
          . have h' : i < ibc := lt_of_le_of_ne (min_le_right iab ibc) (ne_comm.mpr heq')
            have hab := hiab.right
            rw[heq] at hab
            have hbc := hibc.left i h'
            rw[hbc] at hab
            exact hab
        . have heq'' : ibc = i := by
            have choice : iab = i ∨ ibc = i := by
              have := min_choice iab ibc
              nth_rw 1 [eq_comm] at this
              nth_rw 2 [eq_comm] at this
              assumption
            tauto
          have h' : i < iab := lt_of_le_of_ne (min_le_left iab ibc) (ne_comm.mpr heq)
          have hbc := hibc.right
          rw[heq''] at hbc
          have hab := hiab.left i h'
          rw[hab]
          exact hbc
      | inr hbcr =>
        subst hbcr
        left; exact habl
    | inr habr =>
      subst habr
      exact hbc

  le_total := by
    intro a b
    simp only[(· ≤ ·)]
    by_cases heq: a=b
    . tauto
    . by_cases h: ∃ i, (∀ j < i, a j = b j) ∧ a i < b i
      . left;left
        simp only[(· < ·)]
        tauto
      . right;left
        simp only[(· < ·)]
        have hex : ∃ k, ¬ a k = b k := by
          by_contra hnone
          apply heq
          funext i
          by_contra hneq
          exact hnone ⟨i, hneq⟩
        letI : DecidablePred (fun j : Fin n => ¬ a j = b j) :=
          fun j => inferInstanceAs (Decidable ((a : Fin n → T) j ≠ (b : Fin n → T) j))
        let k : Fin n := Fin.find (fun j ↦ ¬ a j = b j) hex
        use k
        constructor
        · intro j hj
          have : ¬ ¬ a j = b j := Fin.find_min hex hj
          simpa [eq_comm] using Classical.not_not.mp this
        · have hkEqPrefix : ∀ j < k, a j = b j := by
            intro j hj
            have : ¬ ¬ a j = b j := Fin.find_min hex hj
            exact Classical.not_not.mp this
          have hkNotLt : ¬ a k < b k := by
            intro hklt
            exact h ⟨k, hkEqPrefix, hklt⟩
          have hkNe : a k ≠ b k := Fin.find_spec hex
          exact lt_of_le_of_ne (le_of_not_gt hkNotLt) (by simpa [ne_comm] using hkNe)

  lt_iff_le_not_ge := by
    intro a b
    simp only[(· ≤ ·)]
    apply Iff.intro
    . intro hab
      constructor
      . tauto
      . simp only[(· < ·)] at *
        rcases hab with ⟨i, hi⟩
        simp
        constructor
        . intro k h
          cases hki : compare k i with
          | eq =>
            simp at hki
            rw[hki]
            exact le_of_lt hi.right
          | lt =>
            simp[compare] at hki
            have := hi.left k hki
            simp[this]
          | gt =>
            simp only[compare,compareOfLessAndEq] at hki
            by_cases hki' : k < i
            . simp[hki'] at hki
            . by_cases hki'' : k = i
              . rw[hki''] at hki
                simp at hki
              . simp[hki'] at hki
                have hgt : k>i := by
                  apply le_of_not_gt at hki'
                  apply lt_of_le_of_ne
                  . assumption
                  . exact fun a ↦ hki'' (id (Eq.symm a))
                specialize h i hgt
                rw[h] at hi
                have hc : a i < a i := hi.right
                simp at hc
        . by_contra heq
          rw[heq] at hi
          simp at hi
    . intro ⟨h₁,h₂⟩
      simp at h₂
      have hne : a ≠ b := by
        rw[ne_comm]; exact h₂.right
      simp[hne] at h₁
      exact h₁

  toDecidableLE :=
    λ a b ↦
      match inferInstanceAs (Decidable (a<b)), inferInstanceAs (Decidable (a=b)) with
      | isTrue h₁, _           => isTrue (Or.inl h₁)
      | _, isTrue h₂           => isTrue (Or.inr h₂)
      | isFalse h₁, isFalse h₂ => isFalse (
        fun h ↦
          match h with
            | Or.inl h' => h₁ h'
            | Or.inr h' => h₂ h'
        )

def Relation (T) (arity: ℕ) := Multiset (Tuple T arity)

def Relation.cast (heq: n=m) (r: Relation T n): Relation T m := by
  subst heq
  exact r

def Relation.cast_eq (r: Relation T n) (s: Relation T m) (heq: n=m) :
  s = r.cast heq ↔ s = r.map (λ t ↦ t.cast heq)
  := by
    simp[Relation.cast, Tuple.cast]
    subst heq
    simp
    exact Iff.of_eq ((congrArg (fun value => s = value) (Multiset.map_id r)).symm)

instance : Add (Relation T arity) := inferInstanceAs (Add (Multiset (Tuple T arity)))
instance : Sub (Relation T arity) := inferInstanceAs (Sub (Multiset (Tuple T arity)))
instance : HMul (Relation T a₁) (Relation T a₂) (Relation T (a₁+a₂)) where
  hMul r s :=
    Multiset.map (λ ((x,y) : (Tuple T a₁)×(Tuple T a₂)) ↦
      Fin.append x y
    ) (Multiset.product r s)

instance : Zero (Relation T n) where zero := (∅: Multiset (Tuple T n))
instance : Zero ((n : ℕ) × Relation T n) where zero := ⟨0,(∅: Multiset (Tuple T 0))⟩

def Database (T) := List (String × Σ n, Relation T n)

def Database.find (n: ℕ) (s: String) (d: Database T) : Option (Relation T n) :=
  let rec f
  | [] => none
  | (s',rn)::tl => if h: n = rn.fst ∧ s=s' then some (Eq.mp (by rw[h.left]) rn.snd) else f tl
  f d

def sortedInsert [LinearOrder α] (x : α) (l : {l : List α // List.Pairwise (· ≤ ·) l}) :
    {l : List α // List.Pairwise (· ≤ ·) l} :=
  ⟨l.val.orderedInsert (· ≤ ·) x, List.Pairwise.orderedInsert x l.val l.property⟩

instance [LinearOrder α] :
  @LeftCommutative α _ sortedInsert where
  left_comm := by
    intros a b l
    refine Subtype.ext ?_
    apply @List.Perm.eq_of_pairwise' α (· ≤ ·)
    · exact List.Pairwise.orderedInsert _ _ (List.Pairwise.orderedInsert _ _ l.property)
    · exact List.Pairwise.orderedInsert _ _ (List.Pairwise.orderedInsert _ _ l.property)
    · show
        List.Perm
          (List.orderedInsert (· ≤ ·) a (List.orderedInsert (· ≤ ·) b l.val))
          (List.orderedInsert (· ≤ ·) b (List.orderedInsert (· ≤ ·) a l.val))
      exact
        (List.perm_orderedInsert (r := (· ≤ ·)) a _).trans <|
          ((List.perm_orderedInsert (r := (· ≤ ·)) b l.val).cons _).trans <|
            (List.Perm.swap _ _ _).trans <|
              (((List.perm_orderedInsert (r := (· ≤ ·)) a l.val).cons _).symm.trans <|
                (List.perm_orderedInsert (r := (· ≤ ·)) b _).symm)

instance [ToString T] : ToString (Relation T n) where
  toString r :=
    String.intercalate "\n" ((r.foldr sortedInsert ⟨[],by simp⟩).val.map toString) ++ "\n"
