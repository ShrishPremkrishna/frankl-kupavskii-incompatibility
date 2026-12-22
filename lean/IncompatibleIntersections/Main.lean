module

public import IncompatibleIntersections.Lower
public import IncompatibleIntersections.Translate

/-!
# The Frankl--Kupavskii conjecture
-/

@[expose] public section

open Finset Filter Topology

namespace IncompatibleIntersections

variable {r s t n : ℕ}

lemma middle_tendsto (t : ℕ) :
    Tendsto (fun n : ℕ => (t * n.choose (n/2) : ℕ) / (2:ℝ)^n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨c,hc⟩ := exists_nat_gt (1/ε)
  obtain ⟨n₀,hn₀⟩ := middle_small (c*t)
  refine ⟨n₀,fun n hn => ?_⟩
  have h1 := hn₀ n hn
  have h2 : (c:ℝ) * (t * n.choose (n/2) : ℕ) ≤ 2^n := by
    have : c * (t * n.choose (n/2)) ≤ 2^n := by rw [← mul_assoc]; exact h1
    exact_mod_cast this
  have cpos : (0:ℝ) < c := lt_trans (by positivity) hc
  have h3 : 1 < ε * c := by rwa [div_lt_iff₀' hε] at hc
  have h4 : (0:ℝ) < 2^n := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ h4]
  nlinarith

/-- A family that satisfies both conditions and has almost half of the density of `G`. -/
lemma joint_lower {N : ℕ} (Nn : N ≤ n) {G : Fam} (hG : Adm r s N G) :
    (#G : ℝ) / 2^N / 2 * (1 - (t * (n-N).choose ((n-N)/2) : ℕ) / 2^(n-N)) ≤ joint r s t n := by
  obtain ⟨D,h1,h2,h3⟩ := lower_family (t := t) Nn hG
  have h4 : (#D : ℝ) / 2^n ≤ joint r s t n := by
    rw [← card_back h1.sub]
    exact le_best (Φ := fun F => Wise r s F ∧ Wise 2 t F) ⟨wise_of_adm h1,wise_of_adm h2⟩
  refine le_trans ?_ h4
  have h5 := card_light (t := t) (Ico N n)
  rw [Nat.card_Ico] at h5
  have h6 : (2:ℝ)^(n-N) ≤ 2 * #(light t (Ico N n)) + (t * (n-N).choose ((n-N)/2) : ℕ) := by
    exact_mod_cast h5
  have h7 : (#G : ℝ) * #(light t (Ico N n)) ≤ #D := by exact_mod_cast h3
  have e : (2:ℝ)^n = 2^N * 2^(n-N) := by rw [← pow_add]; congr 1; omega
  have p1 : (0:ℝ) < 2^N := by positivity
  have p2 : (0:ℝ) < 2^(n-N) := by positivity
  rw [e, le_div_iff₀ (by positivity)]
  have g0 : (0:ℝ) ≤ #G := by positivity
  calc _ = (#G : ℝ) / 2 * (2^(n-N) - (t * (n-N).choose ((n-N)/2) : ℕ)) := by field_simp
    _ ≤ (#G : ℝ) / 2 * (2 * #(light t (Ico N n))) := by gcongr; linarith
    _ = (#G : ℝ) * #(light t (Ico N n)) := by ring
    _ ≤ _ := h7

lemma pair_limit (ht : 1 ≤ t) : Tendsto (single 2 t) atTop (𝓝 (1/2)) := by
  have low : ∀ n, (1:ℝ)/2 * (1 - (t * n.choose (n/2) : ℕ) / 2^n) ≤ single 2 t n := by
    intro n
    have h1 : Adm 2 0 0 {∅} := ⟨by simp,fun f hf => by
      have : univ.biUnion f = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨i,-,hi⟩ := mem_biUnion.1 hz
        rw [mem_singleton.1 (hf i)] at hi
        simp at hi
      rw [this]; simp⟩
    have h2 := joint_lower (t := t) (Nat.zero_le n) h1
    simp only [card_singleton, Nat.cast_one, pow_zero, div_one, Nat.sub_zero] at h2
    refine h2.trans ?_
    obtain ⟨F,h3,h4⟩ := exists_best (n := n) (Φ := fun F => Wise 2 0 F ∧ Wise 2 t F)
      ⟨wise_empty (by norm_num),wise_empty (by norm_num)⟩
    rw [joint, h4]
    exact le_best h3.2
  have high : ∀ n, single 2 t n ≤ 1/2 := by
    intro n
    rw [single_eq (by norm_num)]
    obtain ⟨D,h1,h2⟩ := exists_big (r := 2) (s := t) (n := n) (by norm_num)
    have h3 := card_half (E := range n) h1.sub fun X hX Y hY e => by
      have h4 := h1.cov ![X,Y] (by intro i; fin_cases i <;> simpa)
      have h5 : X ∪ Y ⊆ univ.biUnion ![X,Y] := by
        intro z hz
        rcases mem_union.1 hz with h | h
        · exact mem_biUnion.2 ⟨0,mem_univ _,by simp [h]⟩
        · exact mem_biUnion.2 ⟨1,mem_univ _,by simp [h]⟩
      have h6 := card_le_card h5
      rw [e, card_range] at h6
      omega
    rw [h2, card_range] at h3
    have h4 : (2:ℝ) * big 2 t n ≤ 2^n := by exact_mod_cast h3
    rw [div_le_iff₀ (by positivity)]
    linarith
  have lim : Tendsto (fun n : ℕ => (1:ℝ)/2 * (1 - (t * n.choose (n/2) : ℕ) / 2^n)) atTop
      (𝓝 (1/2 * (1 - 0))) := ((middle_tendsto t).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds low high

/-- For every `r ≥ 3` and `s ≥ 1` the largest density of an `r`-wise `s`-intersecting family has a
limit `q`. If `t` is large, then requiring in addition that the family is pairwise
`t`-intersecting gives a density below `q / 2` for every `n`, and `q / 2` in the limit. -/
theorem half (hr : 3 ≤ r) (hs : 1 ≤ s) : ∃ q : ℝ, Tendsto (single r s) atTop (𝓝 q) ∧
    (∀ n, single r s n ≤ q) ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀,
      Tendsto (single 2 t) atTop (𝓝 (1/2)) ∧ (∀ n, joint r s t n < q / 2) ∧
        Tendsto (joint r s t) atTop (𝓝 (q / 2)) := by
  set N := s+r*s with hN
  have hr1 : 1 ≤ r := by omega
  have core := fun n (hn : N ≤ n) => (from_core hr hs n hn).1
  rw [← hN] at core
  set q : ℝ := (big r s N : ℝ) / 2^N with hq
  have const : ∀ n, N ≤ n → single r s n = q := by
    intro n hn
    rw [single_eq hr1, core n hn, hq]
    have : (2:ℝ)^n = 2^(n-N) * 2^N := by rw [← pow_add]; congr 1; omega
    rw [this]
    push_cast
    field_simp
  have le : ∀ n, single r s n ≤ q := by
    intro n
    have h1 := big_infl (r := r) (s := s) hr1 (show n ≤ n+N by omega)
    rw [show n+N-n = N by omega] at h1
    rw [← const (n+N) (by omega), single_eq hr1, single_eq hr1, div_le_div_iff₀ (by positivity)
      (by positivity), pow_add]
    have h2 : (2:ℝ)^N * big r s n ≤ big r s (n+N) := by exact_mod_cast h1
    have h3 : (0:ℝ) < 2^n := by positivity
    nlinarith
  refine ⟨q,?_,le,?_⟩
  · exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N,fun n hn => (const n hn).symm⟩)
  obtain ⟨t₁,ht₁⟩ := upper (r := r) (s := s) hr hs
  refine ⟨t₁+1,fun t ht => ?_⟩
  have high : ∀ n, joint r s t n < q / 2 := by
    intro n
    obtain ⟨F,h1,h2⟩ := exists_best (n := n) (Φ := fun F => Wise r s F ∧ Wise 2 t F)
      ⟨wise_empty hr1,wise_empty (by norm_num)⟩
    have h3 := ht₁ t (by omega) n _ (adm_of_wise h1.1) (adm_of_wise h1.2)
    rw [card_image_of_injective _ comp_inj, ← hN] at h3
    have h4 : (2:ℝ) * 2^N * #F < big r s N * 2^n := by exact_mod_cast h3
    rw [joint, h2, hq, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨pair_limit (by omega),high,?_⟩
  obtain ⟨G,g1,g2⟩ := exists_big (r := r) (s := s) (n := N) hr1
  have lim : Tendsto (fun n : ℕ => q / 2 *
      (1 - (t * (n-N).choose ((n-N)/2) : ℕ) / 2^(n-N))) atTop (𝓝 (q / 2 * (1 - 0))) :=
    (((middle_tendsto t).comp (tendsto_sub_atTop_nat N)).const_sub 1).const_mul _
  rw [sub_zero, mul_one] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
    (eventually_atTop.2 ⟨N,fun n hn => ?_⟩) (Eventually.of_forall fun n => (high n).le)
  have h := joint_lower (t := t) hn g1
  rwa [g2] at h

/-- For every `r ≥ 3` and `s ≥ 1`, the two properties are incompatible if `t` is large. -/
theorem incompatible (hr : 3 ≤ r) (hs : 1 ≤ s) : ∃ t₀ : ℕ, ∀ t ≥ t₀, Incompatible r s t := by
  obtain ⟨q,h1,-,t₀,h2⟩ := half hr hs
  refine ⟨t₀,fun t ht => ?_⟩
  obtain ⟨h3,-,h4⟩ := h2 t ht
  rw [Incompatible, (h1.mul h3).liminf_eq, h4.liminf_eq]
  ring

/-- The conjecture of Frankl and Kupavskii. -/
theorem conjecture : Conjecture := fun _ hs => incompatible le_rfl hs

end IncompatibleIntersections
