module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

/-!
# Families in complement form, and shifts

We work with families of subsets of `range n`. Passing to complements turns the condition that
any `k` members have `s` common points into the condition `Adm`: any `k` members leave at least
`s` points of `range n` uncovered.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

abbrev Fam := Finset (Finset ℕ)

/-- Any `k` members of `D` leave at least `s` points of `range n` uncovered. -/
structure Adm (k s n : ℕ) (D : Fam) : Prop where
  sub : ∀ A ∈ D, A ⊆ range n
  cov : ∀ f : Fin k → Finset ℕ, (∀ i, f i ∈ D) → #(univ.biUnion f) + s ≤ n

/-- Replace the point `x` by `y`. -/
def mv (x y : ℕ) (A : Finset ℕ) : Finset ℕ := insert y (A.erase x)

/-- `D` contains all subsets of its members, and no right shift changes it. -/
structure Nice (n : ℕ) (D : Fam) : Prop where
  down : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D
  right : ∀ A ∈ D, ∀ x ∈ A, ∀ y ∉ A, x < y → y < n → mv x y A ∈ D

variable {x y z n k s : ℕ} {A B : Finset ℕ} {D E : Fam}

lemma mem_mv : z ∈ mv x y A ↔ z = y ∨ z ≠ x ∧ z ∈ A := by simp [mv]

lemma mv_mv (hx : x ∈ A) (hy : y ∉ A) : mv y x (mv x y A) = A := by
  ext z
  have : x ≠ y := fun h => hy (h ▸ hx)
  simp only [mem_mv]
  by_cases h1 : z = x <;> by_cases h2 : z = y <;> simp_all

lemma card_mv (hx : x ∈ A) (hy : y ∉ A) : #(mv x y A) = #A := by
  have : 0 < #A := card_pos.2 ⟨x,hx⟩
  rw [mv, card_insert_of_notMem (by simp [hy]), card_erase_of_mem hx]
  omega

lemma sum_mv (hx : x ∈ A) (hy : y ∉ A) : ∑ a ∈ mv x y A, a + x = ∑ a ∈ A, a + y := by
  rw [mv, sum_insert (by simp [hy]), ← add_sum_erase A (fun a => a) hx]
  omega

lemma mv_sub (h : A ⊆ range n) (hy : y < n) : mv x y A ⊆ range n := by
  intro z hz
  rcases mem_mv.1 hz with rfl | ⟨_,h'⟩
  · simpa using hy
  · exact h h'

/-- The effect of the shift on one member. -/
def step (x y : ℕ) (D : Fam) (A : Finset ℕ) : Finset ℕ :=
  if x ∈ A ∧ y ∉ A ∧ mv x y A ∉ D then mv x y A else A

/-- The shift `x → y` of a family. -/
def sh (x y : ℕ) (D : Fam) : Fam := D.image (step x y D)

lemma step_inj : Set.InjOn (step x y D) D := by
  intro A hA B hB h
  unfold step at h
  split_ifs at h with h1 h2 h2
  · rw [← mv_mv h1.1 h1.2.1, h, mv_mv h2.1 h2.2.1]
  · exact absurd (h ▸ hB) h1.2.2
  · exact absurd (h ▸ hA) h2.2.2
  · exact h

lemma card_sh : #(sh x y D) = #D := card_image_of_injOn step_inj

lemma sum_sh (g : Finset ℕ → ℕ) : ∑ A ∈ sh x y D, g A = ∑ A ∈ D, g (step x y D A) :=
  sum_image step_inj

lemma card_step : #(step x y D A) = #A := by
  unfold step
  split_ifs with h
  · exact card_mv h.1 h.2.1
  · rfl

lemma mem_sh (ne : x ≠ y) : B ∈ sh x y D ↔
    (B ∈ D ∧ (x ∈ B → y ∉ B → mv x y B ∈ D)) ∨ (y ∈ B ∧ x ∉ B ∧ mv y x B ∈ D) := by
  unfold sh
  rw [mem_image]
  constructor
  · rintro ⟨A,hA,rfl⟩
    unfold step
    split_ifs with h
    · right
      refine ⟨by simp [mem_mv], by simp [mem_mv, ne], ?_⟩
      rwa [mv_mv h.1 h.2.1]
    · left
      refine ⟨hA,fun h1 h2 => ?_⟩
      by_contra h3
      exact h ⟨h1,h2,h3⟩
  · rintro (⟨h1,h2⟩ | ⟨h1,h2,h3⟩)
    · refine ⟨B,h1,?_⟩
      unfold step
      rw [ite_eq_right]
      rintro ⟨a,b,c⟩
      exact c (h2 a b)
    · by_cases hB : B ∈ D
      · refine ⟨B,hB,?_⟩
        unfold step
        rw [ite_eq_right]
        rintro ⟨a,_⟩
        exact h2 a
      · refine ⟨_,h3,?_⟩
        unfold step
        rw [mv_mv h1 h2, ite_eq_left]
        refine ⟨by simp [mem_mv], by simp [mem_mv, ne.symm], hB⟩

lemma sh_sub (h : ∀ A ∈ D, A ⊆ range n) (hy : y < n) : ∀ A ∈ sh x y D, A ⊆ range n := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := mem_image.1 hB
  unfold step
  split_ifs
  · exact mv_sub (h A hA) hy
  · exact h A hA

/-- Shifts preserve admissibility. -/
lemma sh_adm (ne : x ≠ y) (hy : y < n) (h : Adm k s n D) : Adm k s n (sh x y D) := by
  refine ⟨sh_sub h.sub hy, fun f hf => ?_⟩
  by_cases all : ∀ i, f i ∈ D
  · exact h.cov f all
  push Not at all
  obtain ⟨i,hi⟩ := all
  have key : ∀ j, f j ∉ D → y ∈ f j ∧ x ∉ f j ∧ mv y x (f j) ∈ D := by
    intro j hj
    rcases (mem_sh ne).1 (hf j) with h' | h'
    · exact absurd h'.1 hj
    · exact h'
  -- the originals
  let g : Fin k → Finset ℕ := fun j => if f j ∈ D then f j else mv y x (f j)
  have hg : ∀ j, g j ∈ D := by
    intro j
    by_cases hj : f j ∈ D
    · simp [g, hj]
    · simpa [g, hj] using (key j hj).2.2
  have gi : g i = mv y x (f i) := by simp [g, hi]
  have other : ∀ z, z ≠ x → z ≠ y → ∀ j, z ∈ f j → z ∈ g j := by
    intro z h1 h2 j hz
    by_cases hj : f j ∈ D
    · simpa [g, hj] using hz
    · simp only [g, hj, ite_false, mem_mv]
      exact Or.inr ⟨h2,hz⟩
  by_cases hx : x ∈ univ.biUnion f
  · by_cases hy' : y ∈ univ.biUnion g
    · refine le_trans (Nat.add_le_add_right (card_le_card ?_) s) (h.cov g hg)
      intro z hz
      obtain ⟨j,-,hj⟩ := mem_biUnion.1 hz
      by_cases h1 : z = x
      · subst h1
        exact mem_biUnion.2 ⟨i,mem_univ _,by rw [gi]; simp [mem_mv]⟩
      by_cases h2 : z = y
      · subst h2; exact hy'
      exact mem_biUnion.2 ⟨j,mem_univ _,other z h1 h2 j hj⟩
    · obtain ⟨j,-,hj⟩ := mem_biUnion.1 hx
      have jD : f j ∈ D := by
        by_contra hn
        exact (key j hn).2.1 hj
      have gj : g j = f j := by simp [g, jD]
      have yj : y ∉ f j := fun h' => hy' (mem_biUnion.2 ⟨j,mem_univ _,by rwa [gj]⟩)
      have mD : mv x y (f j) ∈ D := by
        rcases (mem_sh ne).1 (hf j) with h' | h'
        · exact h'.2 hj yj
        · exact absurd h'.1 yj
      have ij : i ≠ j := by
        rintro rfl
        exact hi jD
      refine le_trans (Nat.add_le_add_right (card_le_card ?_) s)
        (h.cov (Function.update g j (mv x y (f j))) ?_)
      · intro z hz
        obtain ⟨l,-,hl⟩ := mem_biUnion.1 hz
        by_cases h1 : z = x
        · subst h1
          refine mem_biUnion.2 ⟨i,mem_univ _,?_⟩
          rw [Function.update_of_ne ij, gi]
          simp [mem_mv]
        by_cases h2 : z = y
        · subst h2
          refine mem_biUnion.2 ⟨j,mem_univ _,?_⟩
          simp [mem_mv]
        by_cases lj : l = j
        · subst lj
          refine mem_biUnion.2 ⟨l,mem_univ _,?_⟩
          simp [mem_mv, h1, hl]
        · refine mem_biUnion.2 ⟨l,mem_univ _,?_⟩
          rw [Function.update_of_ne lj]
          exact other z h1 h2 l hl
      · intro l
        by_cases lj : l = j
        · subst lj; simpa using mD
        · rw [Function.update_of_ne lj]; exact hg l
  · refine le_trans (Nat.add_le_add_right ?_ s) (h.cov g hg)
    have yf : y ∈ univ.biUnion f := mem_biUnion.2 ⟨i,mem_univ _,(key i hi).1⟩
    have xg : x ∈ univ.biUnion g := mem_biUnion.2 ⟨i,mem_univ _,by rw [gi]; simp [mem_mv]⟩
    have sub : (univ.biUnion f).erase y ⊆ (univ.biUnion g).erase x := by
      intro z hz
      rw [mem_erase] at hz ⊢
      obtain ⟨j,-,hj⟩ := mem_biUnion.1 hz.2
      have h1 : z ≠ x := by rintro rfl; exact hx hz.2
      exact ⟨h1,mem_biUnion.2 ⟨j,mem_univ _,other z h1 hz.1 j hj⟩⟩
    have := card_le_card sub
    rw [card_erase_of_mem yf, card_erase_of_mem xg] at this
    have : 0 < #(univ.biUnion g) := card_pos.2 ⟨_,xg⟩
    omega

/-- It is enough to remove one point at a time. -/
lemma down_of_erase (h : ∀ A ∈ D, ∀ z ∈ A, A.erase z ∈ D) : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA B hB
    by_cases e : B = A
    · rwa [e]
    · obtain ⟨z,hz,hz'⟩ := exists_of_ssubset (hB.ssubset_of_ne e)
      exact ih _ (erase_ssubset hz) (h A hA z hz) B
        (fun w hw => mem_erase.2 ⟨fun e => hz' (e ▸ hw),hB hw⟩)

lemma sh_down (ne : x ≠ y) (h : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D) : ∀ A ∈ sh x y D, ∀ B ⊆ A, B ∈ sh x y D := by
  refine down_of_erase fun A hA z hz => ?_
  rw [mem_sh ne] at hA ⊢
  rcases hA with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
  · left
    refine ⟨h A h1 _ (erase_subset _ _),fun hx hy => ?_⟩
    have hxA := (mem_erase.1 hx).2
    by_cases hyA : y ∈ A
    · refine h A h1 _ fun w hw => ?_
      rcases mem_mv.1 hw with rfl | hw
      · exact hyA
      · exact (mem_erase.1 hw.2).2
    · refine h _ (h2 hxA hyA) _ fun w hw => ?_
      rcases mem_mv.1 hw with rfl | hw
      · simp [mem_mv]
      · exact mem_mv.2 (Or.inr ⟨hw.1,(mem_erase.1 hw.2).2⟩)
  · by_cases e : z = y
    · subst e
      left
      refine ⟨h _ h3 _ fun w hw => ?_,fun hx _ => absurd (mem_erase.1 hx).2 h2⟩
      rw [mem_erase] at hw
      exact mem_mv.2 (Or.inr hw)
    · right
      refine ⟨mem_erase.2 ⟨fun e' => e e'.symm,h1⟩,fun hx => h2 (mem_erase.1 hx).2,h _ h3 _ fun w hw => ?_⟩
      rcases mem_mv.1 hw with rfl | hw
      · simp [mem_mv]
      · exact mem_mv.2 (Or.inr ⟨hw.1,(mem_erase.1 hw.2).2⟩)

/-- Shifting does not move a family away from a family that is stable under shifts. -/
lemma sh_close (hE : Nice n E) (xy : x < y) (hy : y < n) : #(sh x y D \ E) ≤ #(D \ E) := by
  refine le_trans (card_le_card (t := (D \ E).image (step x y D)) ?_) card_image_le
  intro B hB
  rw [mem_sdiff] at hB
  obtain ⟨A,hA,rfl⟩ := mem_image.1 hB.1
  refine mem_image.2 ⟨A,mem_sdiff.2 ⟨hA,fun hE' => hB.2 ?_⟩,rfl⟩
  unfold step
  split_ifs with h
  · exact hE.right A hE' x h.1 y h.2.1 xy hy
  · exact hE'

/-- Every down-closed family can be shifted to one that no right shift changes. -/
theorem exists_nice (sub : ∀ A ∈ D, A ⊆ range n) (down : ∀ A ∈ D, ∀ B ⊆ A, B ∈ D) :
    ∃ D' : Fam, Nice n D' ∧ (∀ A ∈ D', A ⊆ range n) ∧ (∀ k s, Adm k s n D → Adm k s n D') ∧
      #D' = #D ∧ ∑ A ∈ D', #A = ∑ A ∈ D, #A ∧ ∀ E, Nice n E → #(D' \ E) ≤ #(D \ E) := by
  classical
  let good : Fam → Prop := fun D' => (∀ A ∈ D', ∀ B ⊆ A, B ∈ D') ∧ (∀ A ∈ D', A ⊆ range n) ∧
    (∀ k s, Adm k s n D → Adm k s n D') ∧
    #D' = #D ∧ ∑ A ∈ D', #A = ∑ A ∈ D, #A ∧ ∀ E, Nice n E → #(D' \ E) ≤ #(D \ E)
  let S := (range n).powerset.powerset.filter good
  have hD : D ∈ S := by
    refine mem_filter.2 ⟨mem_powerset.2 fun A hA => mem_powerset.2 (sub A hA),
      down,sub,fun _ _ h => h,rfl,rfl,fun _ _ => le_rfl⟩
  obtain ⟨D',h1,h2⟩ := exists_max_image S (fun D' => ∑ A ∈ D', ∑ a ∈ A, a) ⟨D,hD⟩
  obtain ⟨-,g1,g2,g3,g4,g5,g6⟩ := mem_filter.1 h1
  refine ⟨D',⟨g1,?_⟩,g2,g3,g4,g5,g6⟩
  intro A hA x hx y hy xy yn
  by_contra hn
  have ne := xy.ne
  have mem : sh x y D' ∈ S := by
    refine mem_filter.2 ⟨mem_powerset.2 fun A hA => mem_powerset.2 (sh_sub g2 yn A hA),
      sh_down ne g1,sh_sub g2 yn,fun k s h => sh_adm ne yn (g3 k s h),card_sh.trans g4,?_,
      fun E hE => (sh_close hE xy yn).trans (g6 E hE)⟩
    rw [sum_sh, ← g5]
    exact sum_congr rfl fun _ _ => card_step
  have := h2 _ mem
  rw [sum_sh] at this
  refine absurd this (not_le.2 (sum_lt_sum (fun B _ => ?_) ⟨A,hA,?_⟩))
  · unfold step
    split_ifs with h
    · have := sum_mv h.1 h.2.1
      omega
    · rfl
  · unfold step
    rw [ite_eq_left ⟨hx,hy,hn⟩]
    have := sum_mv hx hy
    omega

end IncompatibleIntersections
