module

public import IncompatibleIntersections.Statement
public import IncompatibleIntersections.Extremal

/-!
# From subsets of `Fin n` to complements in `range n`
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s t n : ℕ}

/-- The complement of `A`, as a set of natural numbers. -/
def comp {n : ℕ} (A : Finset (Fin n)) : Finset ℕ := (univ.filter fun x => x ∉ A).map Fin.valEmbedding

lemma mem_comp {A : Finset (Fin n)} {z : ℕ} : z ∈ comp A ↔ ∃ h : z < n, (⟨z,h⟩ : Fin n) ∉ A := by
  simp only [comp, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨x.2,hx⟩
  · rintro ⟨h,h'⟩; exact ⟨⟨z,h⟩,h',rfl⟩

/-- The complement of a set of natural numbers. -/
def back' (n : ℕ) (B : Finset ℕ) : Finset (Fin n) := univ.filter fun x => (x:ℕ) ∉ B

lemma back_comp (A : Finset (Fin n)) : back' n (comp A) = A := by
  ext x
  simp [back', mem_comp]

lemma comp_back {B : Finset ℕ} (hB : B ⊆ range n) : comp (back' n B) = B := by
  ext z
  rw [mem_comp]
  constructor
  · rintro ⟨h,h'⟩
    simpa [back'] using h'
  · intro h
    exact ⟨mem_range.1 (hB h),by simpa [back'] using h⟩

lemma cover_card (A : Fin r → Finset (Fin n)) :
    #(univ.biUnion fun i => comp (A i)) + #(univ.filter fun x : Fin n => ∀ i, x ∈ A i) = n := by
  have h1 : (univ.biUnion fun i => comp (A i)) =
      (univ.filter fun x : Fin n => ¬ ∀ i, x ∈ A i).map Fin.valEmbedding := by
    ext z
    simp only [mem_biUnion, mem_univ, true_and, mem_comp, mem_map, mem_filter,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i,h,h'⟩
      exact ⟨⟨z,h⟩,fun h'' => h' (h'' i),rfl⟩
    · rintro ⟨x,hx,rfl⟩
      push Not at hx
      obtain ⟨i,hi⟩ := hx
      exact ⟨i,x.2,hi⟩
  rw [h1, card_map, add_comm, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

lemma comp_inj : Function.Injective (comp : Finset (Fin n) → Finset ℕ) :=
  Function.LeftInverse.injective back_comp

/-- `Wise` is `Adm` for the complements. -/
lemma adm_of_wise {F : Finset (Finset (Fin n))} (h : Wise r s F) : Adm r s n (F.image comp) := by
  refine ⟨fun B hB z hz => ?_,fun f hf => ?_⟩
  · obtain ⟨A,-,rfl⟩ := mem_image.1 hB
    exact mem_range.2 (mem_comp.1 hz).1
  · choose A h1 h2 using fun i => mem_image.1 (hf i)
    have h3 := h A h1
    have h4 := cover_card A
    simp only [h2] at h4
    change #(univ.biUnion f) + _ = n at h4
    omega

lemma wise_of_adm {D : Fam} (h : Adm r s n D) : Wise r s (D.image (back' n)) := by
  intro A hA
  choose f h1 h2 using fun i => mem_image.1 (hA i)
  have h3 := h.cov f h1
  have h4 := cover_card A
  have h5 : ∀ i, comp (A i) = f i := fun i => by rw [← h2 i, comp_back (h.sub _ (h1 i))]
  simp only [h5] at h4
  change #(univ.biUnion f) + _ = n at h4
  omega

lemma card_back {D : Fam} (h : ∀ A ∈ D, A ⊆ range n) : #(D.image (back' n)) = #D := by
  refine card_image_of_injOn fun A hA B hB e => ?_
  rw [← comp_back (h A hA), ← comp_back (h B hB)]
  exact congrArg comp e

/-- The largest density is attained. -/
lemma exists_best {Φ : Finset (Finset (Fin n)) → Prop} (h0 : Φ ∅) :
    ∃ F, Φ F ∧ best n Φ = (#F : ℝ) / 2^n := by
  classical
  have ne : (univ.filter Φ).Nonempty := ⟨∅,mem_filter.2 ⟨mem_univ _,h0⟩⟩
  obtain ⟨F,h1,h2⟩ := exists_mem_eq_sup _ ne card
  refine ⟨F,(mem_filter.1 h1).2,?_⟩
  unfold best
  rw [← h2]

lemma le_best {Φ : Finset (Finset (Fin n)) → Prop} {F : Finset (Finset (Fin n))} (h : Φ F) :
    (#F : ℝ) / 2^n ≤ best n Φ := by
  classical
  have h1 : #F ≤ (univ.filter Φ).sup card := le_sup (f := card) (mem_filter.2 ⟨mem_univ _,h⟩)
  have h2 : (#F : ℝ) ≤ ((univ.filter Φ).sup card : ℕ) := by exact_mod_cast h1
  unfold best
  gcongr

lemma wise_empty (hr : 1 ≤ r) : Wise r s (∅ : Finset (Finset (Fin n))) :=
  fun _ hA => absurd (hA ⟨0,hr⟩) (by simp)

/-- The largest density of an `r`-wise `s`-intersecting family in terms of `big`. -/
lemma single_eq (hr : 1 ≤ r) : single r s n = (big r s n : ℝ) / 2^n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨F,h1,h2⟩ := exists_best (n := n) (Φ := Wise r s) (wise_empty hr)
    rw [single, h2]
    have h3 := le_big (adm_of_wise h1)
    rw [card_image_of_injective _ comp_inj] at h3
    have h4 : (#F : ℝ) ≤ big r s n := by exact_mod_cast h3
    gcongr
  · obtain ⟨D,h1,h2⟩ := exists_big (r := r) (s := s) (n := n) hr
    rw [← h2, ← card_back h1.sub]
    exact le_best (wise_of_adm h1)

end IncompatibleIntersections
