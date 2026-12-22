module

public import IncompatibleIntersections.Extremal
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Prefixes

Frankl's inequality for families that are stable under shifts, and the fact that most subsets of
`range n` have at least a third of all points in every long prefix.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s n k : ℕ} {D : Fam} {A : Finset ℕ}

/-- Frankl's prefix inequality. -/
theorem prefix_sum (hs : 1 ≤ s) (nice : Nice n D) (adm : Adm r s n D) :
    ∀ (u : ℕ) (f : Fin r → Finset ℕ), (∀ i, f i ∈ D) → #(range n \ univ.biUnion f) = u →
      ∃ j ≤ n, ∑ i, #(f i ∩ range j) + s ≤ j := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
  intro f hf hu
  set K := range n \ univ.biUnion f with hK
  have sub : univ.biUnion f ⊆ range n := biUnion_subset.2 fun i _ => adm.sub _ (hf i)
  have total : s ≤ #K := by
    have h1 := adm.cov f hf
    have h2 := card_sdiff_add_card_eq_card sub
    rw [card_range, ← hK] at h2
    omega
  have ex : ∃ j, s ≤ #(K ∩ range j) := ⟨n,by
    rwa [inter_eq_left.2 sdiff_subset]⟩
  classical
  obtain ⟨j,hj,hj'⟩ : ∃ j, s ≤ #(K ∩ range j) ∧ ∀ i < j, #(K ∩ range i) < s :=
    ⟨Nat.find ex,Nat.find_spec ex,fun i hi => not_le.1 (Nat.find_min ex hi)⟩
  obtain ⟨q,rfl⟩ : ∃ q, j = q+1 := by
    rcases j with _ | q
    · simp at hj; omega
    · exact ⟨q,rfl⟩
  have hq := hj' q (Nat.lt_succ_self q)
  have split : K ∩ range (q+1) ⊆ insert q (K ∩ range q) := by
    intro z hz
    obtain ⟨h1,h2⟩ := mem_inter.1 hz
    have := mem_range.1 h2
    by_cases e : z = q
    · exact mem_insert.2 (Or.inl e)
    · exact mem_insert_of_mem (mem_inter.2 ⟨h1,mem_range.2 (by omega)⟩)
  have qK : q ∈ K := by
    by_contra h
    have : K ∩ range (q+1) ⊆ K ∩ range q := by
      intro z hz
      rcases mem_insert.1 (split hz) with e | h'
      · exact absurd (e ▸ (mem_inter.1 hz).1) h
      · exact h'
    have := card_le_card this
    omega
  have exact' : #(K ∩ range (q+1)) = s := by
    have := (card_le_card split).trans (card_insert_le _ _)
    omega
  obtain ⟨qn,qf⟩ := mem_sdiff.1 qK
  have qn := mem_range.1 qn
  have qf' : ∀ i, q ∉ f i := fun i h => qf (mem_biUnion.2 ⟨i,mem_univ _,h⟩)
  by_cases dis : ∀ i i', i ≠ i' → Disjoint (f i ∩ range (q+1)) (f i' ∩ range (q+1))
  · refine ⟨q+1,qn,?_⟩
    rw [← card_biUnion fun i _ i' _ h => dis i i' h]
    have h1 : range (q+1) = (univ.biUnion fun i => f i ∩ range (q+1)) ∪ (K ∩ range (q+1)) := by
      ext z
      simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_inter, hK, mem_sdiff]
      constructor
      · intro hz
        by_cases h : ∃ i, z ∈ f i
        · obtain ⟨i,hi⟩ := h
          exact Or.inl ⟨i,hi,hz⟩
        · exact Or.inr ⟨⟨mem_range.2 (by have := mem_range.1 hz; omega),h⟩,hz⟩
      · rintro (⟨i,-,h⟩ | ⟨-,h⟩) <;> exact h
    have h2 : Disjoint (univ.biUnion fun i => f i ∩ range (q+1)) (K ∩ range (q+1)) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
      exact (mem_sdiff.1 (mem_inter.1 hz').1).2 (mem_biUnion.2 ⟨i,mem_univ _,(mem_inter.1 hi).1⟩)
    have h3 := congrArg card h1
    rw [card_union_of_disjoint h2, card_range, exact'] at h3
    omega
  push Not at dis
  obtain ⟨i,i',ne,nd⟩ := dis
  obtain ⟨a,a1,a2⟩ := not_disjoint_iff.1 nd
  obtain ⟨a1,a3⟩ := mem_inter.1 a1
  have a2 := (mem_inter.1 a2).1
  have aq : a < q := by
    have := mem_range.1 a3
    have : a ≠ q := fun e => qf' i (e ▸ a1)
    omega
  let f' := Function.update f i (mv a q (f i))
  have f'i : f' i = mv a q (f i) := Function.update_self ..
  have f'l : ∀ l, l ≠ i → f' l = f l := fun l h => Function.update_of_ne h _ _
  have hf' : ∀ l, f' l ∈ D := by
    intro l
    by_cases e : l = i
    · rw [e, f'i]; exact nice.right _ (hf i) a a1 q (qf' i) aq qn
    · rw [f'l l e]; exact hf l
  have cov : univ.biUnion f ⊆ univ.biUnion f' := by
    intro z hz
    obtain ⟨l,-,hl⟩ := mem_biUnion.1 hz
    by_cases e : l = i
    · by_cases e' : z = a
      · exact mem_biUnion.2 ⟨i',mem_univ _,by rw [f'l i' ne.symm, e']; exact a2⟩
      · exact mem_biUnion.2 ⟨i,mem_univ _,by rw [f'i]; exact mem_mv.2 (Or.inr ⟨e',e ▸ hl⟩)⟩
    · exact mem_biUnion.2 ⟨l,mem_univ _,by rwa [f'l l e]⟩
  have smaller : #(range n \ univ.biUnion f') < u := by
    rw [← hu]
    refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl cov,fun h => ?_⟩
    exact (mem_sdiff.1 (h qK)).2 (mem_biUnion.2 ⟨i,mem_univ _,by
      rw [f'i]; exact mem_mv.2 (Or.inl rfl)⟩)
  obtain ⟨j,jn,hj⟩ := ih _ smaller f' hf' rfl
  by_cases between : a < j ∧ j ≤ q
  · exfalso
    have h1 : #(range j) ≤ #(univ.biUnion fun l => f' l ∩ range j) + #(K ∩ range q) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro z hz
      have hz' := mem_range.1 hz
      by_cases h : z ∈ univ.biUnion f'
      · obtain ⟨l,-,hl⟩ := mem_biUnion.1 h
        exact mem_union_left _ (mem_biUnion.2 ⟨l,mem_univ _,mem_inter.2 ⟨hl,hz⟩⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨mem_sdiff.2 ⟨mem_range.2 (by omega),
          fun h' => h (cov h')⟩,mem_range.2 (by omega)⟩)
    have h2 : #(univ.biUnion fun l => f' l ∩ range j) ≤ ∑ l, #(f' l ∩ range j) := card_biUnion_le
    rw [card_range] at h1
    omega
  · refine ⟨j,jn,le_trans (le_of_eq ?_) hj⟩
    congr 1
    refine sum_congr rfl fun l _ => ?_
    by_cases e : l = i
    · rw [e, f'i]
      by_cases h : j ≤ a
      · congr 1
        ext z
        simp only [mem_inter, mem_mv, mem_range]
        constructor
        · rintro ⟨h1,h2⟩; exact ⟨Or.inr ⟨by omega,h1⟩,h2⟩
        · rintro ⟨h1 | h1,h2⟩
          · omega
          · exact ⟨h1.2,h2⟩
      · have : mv a q (f i) ∩ range j = mv a q (f i ∩ range j) := by
          ext z
          simp only [mem_inter, mem_mv, mem_range]
          constructor
          · rintro ⟨h1 | h1,h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1.1,h1.2,h2⟩
          · rintro (h1 | h1)
            · exact ⟨Or.inl h1,by omega⟩
            · exact ⟨Or.inr ⟨h1.1,h1.2.1⟩,h1.2.2⟩
        rw [this, card_mv (mem_inter.2 ⟨a1,mem_range.2 (by omega)⟩)
          (fun h => qf' i (mem_inter.1 h).1)]
    · rw [f'l l e]

/-- Every prefix longer than `k` contains at least one `r`-th of its points in `A`. -/
def Rich (r k n : ℕ) (A : Finset ℕ) : Prop := ∀ j, k < j → j ≤ n → j ≤ r * #(A ∩ range j)

open Classical in
/-- The traces on `range k` of the rich members of `D`, and their subsets. -/
noncomputable def traces (r k n : ℕ) (D : Fam) : Fam :=
  lower ((D.filter (Rich r k n)).image fun A => A ∩ range k)

lemma mem_traces {P : Finset ℕ} :
    P ∈ traces r k n D ↔ ∃ A ∈ D, Rich r k n A ∧ P ⊆ A ∩ range k := by
  classical
  simp [traces, mem_lower, and_assoc]

lemma traces_nice (kn : k ≤ n) (nice : Nice n D) : Nice k (traces r k n D) := by
  refine ⟨fun P hP R hR => ?_,fun P hP x hx y hy xy yk => ?_⟩
  · obtain ⟨A,h1,h2,h3⟩ := mem_traces.1 hP
    exact mem_traces.2 ⟨A,h1,h2,hR.trans h3⟩
  · obtain ⟨A,h1,h2,h3⟩ := mem_traces.1 hP
    obtain ⟨xA,xk⟩ := mem_inter.1 (h3 hx)
    by_cases yA : y ∈ A
    · refine mem_traces.2 ⟨A,h1,h2,fun z hz => ?_⟩
      rcases mem_mv.1 hz with h | h
      · exact h ▸ mem_inter.2 ⟨yA,mem_range.2 yk⟩
      · exact h3 h.2
    · refine mem_traces.2 ⟨mv x y A,nice.right A h1 x xA y yA xy (by omega),fun j hj jn => ?_,
        fun z hz => ?_⟩
      · have : mv x y A ∩ range j = mv x y (A ∩ range j) := by
          ext z
          simp only [mem_inter, mem_mv, mem_range]
          constructor
          · rintro ⟨h1 | h1,h2⟩
            · exact Or.inl h1
            · exact Or.inr ⟨h1.1,h1.2,h2⟩
          · rintro (h1 | h1)
            · exact ⟨Or.inl h1,by omega⟩
            · exact ⟨Or.inr ⟨h1.1,h1.2.1⟩,h1.2.2⟩
        rw [this, card_mv (mem_inter.2 ⟨xA,mem_range.2 (by omega)⟩)
          (fun h => yA (mem_inter.1 h).1)]
        exact h2 j hj jn
      · rcases mem_mv.1 hz with h | h
        · exact mem_inter.2 ⟨mem_mv.2 (Or.inl h),mem_range.2 (by omega)⟩
        · obtain ⟨h4,h5⟩ := mem_inter.1 (h3 h.2)
          exact mem_inter.2 ⟨mem_mv.2 (Or.inr ⟨h.1,h4⟩),h5⟩

lemma traces_adm (hr : 1 ≤ r) (hs : 1 ≤ s) (nice : Nice n D) (adm : Adm r s n D) :
    Adm r s k (traces r k n D) := by
  refine ⟨fun P hP => ?_,fun f hf => ?_⟩
  · obtain ⟨A,-,-,h⟩ := mem_traces.1 hP
    exact h.trans inter_subset_right
  · choose A h1 h2 h3 using fun i => mem_traces.1 (hf i)
    obtain ⟨j,jn,hj⟩ := prefix_sum hs nice adm _ A h1 rfl
    have jk : j ≤ k := by
      by_contra h
      have h4 : ∑ _i : Fin r, j ≤ ∑ i, r * #(A i ∩ range j) :=
        sum_le_sum fun i _ => h2 i j (by omega) jn
      rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h4
      have := Nat.le_of_mul_le_mul_left h4 (by omega)
      omega
    have h5 : univ.biUnion f ⊆ (univ.biUnion fun i => A i ∩ range j) ∪ Ico j k := by
      intro z hz
      obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
      obtain ⟨h6,h7⟩ := mem_inter.1 (h3 i hi)
      by_cases e : z < j
      · exact mem_union_left _ (mem_biUnion.2 ⟨i,mem_univ _,mem_inter.2 ⟨h6,mem_range.2 e⟩⟩)
      · exact mem_union_right _ (mem_Ico.2 ⟨by omega,mem_range.1 h7⟩)
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    have h7 : #(univ.biUnion fun i => A i ∩ range j) ≤ ∑ i, #(A i ∩ range j) := card_biUnion_le
    rw [Nat.card_Ico] at h6
    omega

/-- There are few sets with less than a third of the points. -/
lemma few_thin (j : ℕ) :
    (#((range j).powerset.filter fun B => 3 * #B < j) : ℝ) ≤ (189/200)^j * 2^j := by
  have h1 : (#((range j).powerset.filter fun B => 3 * #B < j) : ℝ) * (4/5)^j ≤ (189/125)^j := by
    calc _ = ∑ _B ∈ (range j).powerset.filter (fun B => 3 * #B < j), ((4:ℝ)/5)^j := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ B ∈ (range j).powerset.filter (fun B => 3 * #B < j), ((64:ℝ)/125)^(#B) := by
          refine sum_le_sum fun B hB => ?_
          have := (mem_filter.1 hB).2
          rw [show (64:ℝ)/125 = (4/5)^3 by norm_num, ← pow_mul]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) this.le
      _ ≤ ∑ B ∈ (range j).powerset, ((64:ℝ)/125)^(#B) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = (189/125)^j := by
          have := Finset.sum_pow_mul_eq_add_pow ((64:ℝ)/125) 1 (range j)
          simp only [one_pow, mul_one, card_range] at this
          rw [this]; norm_num
  have h2 : ((189:ℝ)/200)^j * 2^j * (4/5)^j = (189/125)^j := by
    rw [← mul_pow, ← mul_pow]; norm_num
  rw [← h2] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

open Classical in
/-- Most sets are rich. -/
lemma few_poor (hr : 3 ≤ r) (c : ℕ) : ∃ k₀, ∀ k ≥ k₀, ∀ n,
    2^c * #((range n).powerset.filter fun A => ¬ Rich r k n A) ≤ 2^n := by
  obtain ⟨k₀,hk₀⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < (1/2)^c * (11/200) by positivity)
    (show (189:ℝ)/200 < 1 by norm_num)
  refine ⟨k₀,fun k hk n => ?_⟩
  have cov : (range n).powerset.filter (fun A => ¬ Rich r k n A) ⊆ (Ico (k+1) (n+1)).biUnion
      fun j => infl j n ((range j).powerset.filter fun B => 3 * #B < j) := by
    intro A hA
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    unfold Rich at h2
    push Not at h2
    obtain ⟨j,h3,h4,h5⟩ := h2
    refine mem_biUnion.2 ⟨j,mem_Ico.2 ⟨by omega,by omega⟩,mem_infl.2 ⟨mem_powerset.1 h1,
      mem_filter.2 ⟨mem_powerset.2 inter_subset_right,?_⟩⟩⟩
    have := Nat.mul_le_mul_right #(A ∩ range j) hr
    omega
  have h1 : (#((range n).powerset.filter fun A => ¬ Rich r k n A) : ℝ) ≤
      ∑ j ∈ Ico (k+1) (n+1), (189/200:ℝ)^j * 2^n := by
    calc _ ≤ ((∑ j ∈ Ico (k+1) (n+1),
            #(infl j n ((range j).powerset.filter fun B => 3 * #B < j)) : ℕ) : ℝ) := by
          exact_mod_cast (card_le_card cov).trans card_biUnion_le
      _ ≤ _ := by
          rw [Nat.cast_sum]
          refine sum_le_sum fun j hj => ?_
          have jn := (mem_Ico.1 hj).2
          rw [card_infl (by omega) fun B hB => mem_powerset.1 (mem_filter.1 hB).1]
          push_cast
          calc _ ≤ (2:ℝ)^(n-j) * ((189/200)^j * 2^j) := by
                gcongr
                exact few_thin j
            _ = (189/200)^j * (2^(n-j) * 2^j) := by ring
            _ = _ := by rw [← pow_add]; congr 2; omega
  have h2 : ∑ j ∈ Ico (k+1) (n+1), (189/200:ℝ)^j ≤ (1/2)^c := by
    have h3 : ∑ j ∈ Ico (k+1) (n+1), (189/200:ℝ)^j ≤ (189/200)^(k+1) * (200/11) := by
      rw [sum_Ico_eq_sum_range]
      simp only [pow_add _ (k+1), ← mul_sum]
      gcongr
      have : ∀ m, ∑ i ∈ range m, (189/200:ℝ)^i ≤ 200/11 := by
        intro m
        have := geom_sum_eq (show (189:ℝ)/200 ≠ 1 by norm_num) m
        rw [this]
        have : (0:ℝ) ≤ (189/200)^m := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith
      exact this _
    have h4 : (189/200:ℝ)^(k+1) ≤ (189/200)^k₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith
  have h3 : (#((range n).powerset.filter fun A => ¬ Rich r k n A) : ℝ) ≤ (1/2)^c * 2^n := by
    refine h1.trans ?_
    rw [← sum_mul]
    gcongr
  have h4 : (2:ℝ)^c * #((range n).powerset.filter fun A => ¬ Rich r k n A) ≤ 2^n := by
    calc _ ≤ (2:ℝ)^c * ((1/2)^c * 2^n) := by gcongr
      _ = 2^n := by rw [← mul_assoc, ← mul_pow]; norm_num
  exact_mod_cast h4

end IncompatibleIntersections
