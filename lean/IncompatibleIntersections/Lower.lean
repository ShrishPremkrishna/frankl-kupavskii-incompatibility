module

public import IncompatibleIntersections.Upper

/-!
# Families that reach the bound in the limit

We take a largest family on the first `N` points and keep the members with slightly less than half
of the remaining points (in complement form).
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s t n N : ℕ}

/-- The subsets of `E` with `2 * |Y| + t ≤ |E|`. -/
def light (t : ℕ) (E : Finset ℕ) : Fam := E.powerset.filter fun Y => 2 * #Y + t ≤ #E

lemma mem_light {E Y : Finset ℕ} : Y ∈ light t E ↔ Y ⊆ E ∧ 2 * #Y + t ≤ #E := by simp [light]

/-- Almost half of all subsets are light. -/
lemma card_light (E : Finset ℕ) :
    2^(#E) ≤ 2 * #(light t E) + t * (#E).choose (#E/2) := by
  set e := #E with he
  let H : Fam := E.powerset.filter fun Y => e + t ≤ 2 * #Y
  let R : Fam := E.powerset.filter fun Y => e < 2 * #Y + t ∧ 2 * #Y < e + t
  have cH : #H = #(light t E) := by
    refine card_bij (fun Y _ => E \ Y) ?_ ?_ ?_
    · intro Y hY
      obtain ⟨h1,h2⟩ := mem_filter.1 hY
      have h3 := card_sdiff_add_card_eq_card (mem_powerset.1 h1)
      exact mem_light.2 ⟨sdiff_subset,by omega⟩
    · intro Y hY Z hZ h
      have h : E \ Y = E \ Z := h
      rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hY).1), h,
        Finset.sdiff_sdiff_eq_self (mem_powerset.1 (mem_filter.1 hZ).1)]
    · intro Y hY
      obtain ⟨h1,h2⟩ := mem_light.1 hY
      have h3 := card_sdiff_add_card_eq_card h1
      exact ⟨E \ Y,mem_filter.2 ⟨mem_powerset.2 sdiff_subset,by omega⟩,
        Finset.sdiff_sdiff_eq_self h1⟩
  obtain ⟨a,ha⟩ : ∃ a, ∀ i, e < 2 * i + t → 2 * i < e + t → a ≤ i ∧ i < a + t := by
    by_cases h : t ≤ e
    · exact ⟨(e-t)/2+1,fun i h1 h2 => by omega⟩
    · exact ⟨0,fun i h1 h2 => by omega⟩
  have cR : #R ≤ t * e.choose (e/2) := by
    have h1 : R ⊆ (Ico a (a+t)).biUnion fun i => E.powersetCard i := by
      intro Y hY
      obtain ⟨h1,h2,h3⟩ := mem_filter.1 hY
      exact mem_biUnion.2 ⟨#Y,mem_Ico.2 (ha _ h2 h3),mem_powersetCard.2 ⟨mem_powerset.1 h1,rfl⟩⟩
    calc _ ≤ ∑ i ∈ Ico a (a+t), #(E.powersetCard i) := (card_le_card h1).trans card_biUnion_le
      _ ≤ ∑ _i ∈ Ico a (a+t), e.choose (e/2) := sum_le_sum fun i _ => by
          rw [card_powersetCard]; exact Nat.choose_le_middle i e
      _ = _ := by rw [sum_const, Nat.card_Ico, smul_eq_mul]; congr 1; omega
  have cov : E.powerset ⊆ light t E ∪ H ∪ R := by
    intro Y hY
    by_cases h1 : 2 * #Y + t ≤ e
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hY,h1⟩))
    by_cases h2 : e + t ≤ 2 * #Y
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hY,h2⟩))
    · exact mem_union_right _ (mem_filter.2 ⟨hY,by omega,by omega⟩)
  have h1 := card_le_card cov
  have h2 := card_union_le (light t E ∪ H) R
  have h3 := card_union_le (light t E) H
  rw [card_powerset, ← he] at h1
  omega

/-- The construction. -/
lemma lower_family (Nn : N ≤ n) {G : Fam} (hG : Adm r s N G) :
    ∃ D, Adm r s n D ∧ Adm 2 t n D ∧ #G * #(light t (Ico N n)) ≤ #D := by
  let D : Fam := (infl N n G).filter fun A => A ∩ Ico N n ∈ light t (Ico N n)
  have sub : ∀ A ∈ D, A ⊆ range n := fun A hA => (mem_infl.1 (mem_filter.1 hA).1).1
  refine ⟨D,⟨sub,fun f hf => (infl_adm Nn hG).cov f fun i => (mem_filter.1 (hf i)).1⟩,
    ⟨sub,fun f hf => ?_⟩,?_⟩
  · have h1 : univ.biUnion f ⊆ range N ∪ (f 0 ∩ Ico N n ∪ f 1 ∩ Ico N n) := by
      intro z hz
      obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
      have zn := mem_range.1 (sub _ (hf i) hi)
      by_cases zN : z < N
      · exact mem_union_left _ (mem_range.2 zN)
      · refine mem_union_right _ ?_
        have : z ∈ Ico N n := mem_Ico.2 ⟨by omega,zn⟩
        fin_cases i
        · exact mem_union_left _ (mem_inter.2 ⟨hi,this⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨hi,this⟩)
    have h2 := card_le_card h1
    have h3 := card_union_le (range N) (f 0 ∩ Ico N n ∪ f 1 ∩ Ico N n)
    have h4 := card_union_le (f 0 ∩ Ico N n) (f 1 ∩ Ico N n)
    have h5 := (mem_light.1 (mem_filter.1 (hf 0)).2).2
    have h6 := (mem_light.1 (mem_filter.1 (hf 1)).2).2
    rw [card_range] at h3
    rw [Nat.card_Ico] at h5 h6
    omega
  · rw [card_by_trace (N := N) sub]
    have GP : G ⊆ (range N).powerset := fun P hP => mem_powerset.2 (hG.sub P hP)
    calc _ = ∑ _P ∈ G, #(light t (Ico N n)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ G, #(sec N n D P) := sum_le_sum fun P hP => card_le_card fun Y hY => ?_
      _ ≤ _ := sum_le_sum_of_subset GP
    obtain ⟨h1,-⟩ := mem_light.1 hY
    have a1 := fun {z} (h : z ∈ P) => mem_range.1 (hG.sub P hP h)
    have a2 := fun {z} (h : z ∈ Y) => mem_Ico.1 (h1 h)
    have e1 : (P ∪ Y) ∩ range N = P := by
      ext z
      simp only [mem_inter, mem_union, mem_range]
      constructor
      · rintro ⟨h | h,h'⟩
        · exact h
        · have := a2 h; omega
      · exact fun h => ⟨Or.inl h,a1 h⟩
    have e2 : (P ∪ Y) ∩ Ico N n = Y := by
      ext z
      simp only [mem_inter, mem_union, mem_Ico]
      constructor
      · rintro ⟨h | h,h'⟩
        · have := a1 h; omega
        · exact h
      · exact fun h => ⟨Or.inr h,a2 h⟩
    refine mem_sec.2 ⟨h1,mem_filter.2 ⟨mem_infl.2 ⟨union_subset ?_ ?_,by rwa [e1]⟩,by rwa [e2]⟩⟩
    · exact fun z hz => mem_range.2 (by have := a1 hz; omega)
    · exact fun z hz => mem_range.2 (a2 hz).2

end IncompatibleIntersections
