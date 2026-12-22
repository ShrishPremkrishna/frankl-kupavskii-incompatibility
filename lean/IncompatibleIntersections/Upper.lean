module

public import IncompatibleIntersections.Stability
public import IncompatibleIntersections.Prefix
public import IncompatibleIntersections.Cross

/-!
# The upper bound

A family that satisfies both conditions has less than half the limiting density of the largest
`r`-wise `s`-intersecting families.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s t n N : ℕ} {D G : Fam} {P : Finset ℕ}

/-- The sets `Y` outside `range N` for which `P ∪ Y` is a member. -/
def sec (N n : ℕ) (D : Fam) (P : Finset ℕ) : Fam := (Ico N n).powerset.filter fun Y => P ∪ Y ∈ D

lemma mem_sec {Y : Finset ℕ} : Y ∈ sec N n D P ↔ Y ⊆ Ico N n ∧ P ∪ Y ∈ D := by simp [sec]

/-- The size of a family, sorted by traces on `range N`. -/
lemma card_by_trace (sub : ∀ A ∈ D, A ⊆ range n) :
    #D = ∑ P ∈ (range N).powerset, #(sec N n D P) := by
  rw [card_eq_sum_card_fiberwise (f := fun A => A ∩ range N) (t := (range N).powerset)
    (fun A _ => by simp)]
  refine sum_congr rfl fun X hX => ?_
  rw [mem_powerset] at hX
  refine card_bij (fun A _ => A ∩ Ico N n) ?_ ?_ ?_
  · intro A hA
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    refine mem_sec.2 ⟨inter_subset_right,?_⟩
    rw [← h2, split_union (sub A h1)]
    exact h1
  · intro A hA B hB h
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    obtain ⟨h3,h4⟩ := mem_filter.1 hB
    have h : A ∩ Ico N n = B ∩ Ico N n := h
    rw [← split_union (a := N) (sub A h1), ← split_union (a := N) (sub B h3), h, h2, h4]
  · intro J hJ
    obtain ⟨h1,h2⟩ := mem_sec.1 hJ
    have a1 := fun {z} (h : z ∈ X) => mem_range.1 (hX h)
    have a2 := fun {z} (h : z ∈ J) => mem_Ico.1 (h1 h)
    refine ⟨X ∪ J,mem_filter.2 ⟨h2,?_⟩,?_⟩
    · ext z
      simp only [mem_inter, mem_union, mem_range]
      constructor
      · rintro ⟨h | h,h'⟩
        · exact h
        · have := a2 h; omega
      · exact fun h => ⟨Or.inl h,a1 h⟩
    · ext z
      simp only [mem_inter, mem_union, mem_Ico]
      constructor
      · rintro ⟨h | h,h'⟩
        · have := a1 h; omega
        · exact h
      · exact fun h => ⟨Or.inr h,a2 h⟩

/-- Sections of a family in which any two members leave `N+2` points uncovered. -/
lemma sec_pair (Nn : N ≤ n) (ht : N+2 ≤ t) (adm : Adm 2 t n D) :
    ∀ X ∈ sec N n D P, ∀ Y ∈ sec N n D P, #(X ∪ Y) + 2 ≤ #(Ico N n) := by
  intro X hX Y hY
  obtain ⟨-,h1⟩ := mem_sec.1 hX
  obtain ⟨-,h2⟩ := mem_sec.1 hY
  have h3 := adm.cov ![P ∪ X,P ∪ Y] (by intro i; fin_cases i <;> simpa)
  have h4 : X ∪ Y ⊆ univ.biUnion ![P ∪ X,P ∪ Y] := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact mem_biUnion.2 ⟨0,mem_univ _,by simp [h]⟩
    · exact mem_biUnion.2 ⟨1,mem_univ _,by simp [h]⟩
  have := card_le_card h4
  rw [Nat.card_Ico]
  omega

lemma sec_half (Nn : N ≤ n) (ht : N+2 ≤ t) (adm : Adm 2 t n D) :
    2 * #(sec N n D P) < 2^(n-N) := by
  have := card_lt_half (E := Ico N n) (U := sec N n D P) (fun X hX => (mem_sec.1 hX).1)
    (sec_pair Nn ht adm)
  rwa [Nat.card_Ico] at this

/-- A trace outside `G` has a small section, if the sections of the traces in `G` are large. -/
lemma outside (hr : 3 ≤ r) (sN : s ≤ N) (Nn : N ≤ n) (nice : Nice n D) (adm : Adm r s n D)
    (hG : Adm r s N G) (mx : #G = big r s N) (big' : ∀ X ∈ G, 2^(n-N) ≤ 4 * #(sec N n D X))
    (hP : P ⊆ range N) (hPG : P ∉ G) :
    ∃ X ∈ G, ∃ Y ∈ G, ∀ A ∈ sec N n D X, ∀ B ∈ sec N n D Y, ∀ C ∈ sec N n D P,
      A ∪ B ∪ C ≠ Ico N n := by
  obtain ⟨i,j,k,h,ji,ki,jk,hi,hh,hc⟩ := completion hr sN hG mx hP hPG
  have pos : 0 < 2^(n-N) := by positivity
  have base : ∀ X ∈ G, X ∈ D := by
    intro X hX
    have h1 := big' X hX
    obtain ⟨Y,hY⟩ := card_pos.1 (show 0 < #(sec N n D X) by omega)
    exact nice.down _ (mem_sec.1 hY).2 _ subset_union_left
  refine ⟨h j,hh j ji,h k,hh k ki,fun A hA B hB C hC e => ?_⟩
  classical
  let u : Fin r → Finset ℕ := fun l =>
    if l = i then P ∪ C else if l = j then h j ∪ A else if l = k then h k ∪ B else h l
  have ui : u i = P ∪ C := by simp [u]
  have uj : u j = h j ∪ A := by simp [u, ji]
  have uk : u k = h k ∪ B := by simp [u, ki, jk.symm]
  have hu : ∀ l, u l ∈ D := by
    intro l
    by_cases e1 : l = i
    · rw [e1, ui]; exact (mem_sec.1 hC).2
    by_cases e2 : l = j
    · rw [e2, uj]; exact (mem_sec.1 hA).2
    by_cases e3 : l = k
    · rw [e3, uk]; exact (mem_sec.1 hB).2
    simpa [u, e1, e2, e3] using base _ (hh l e1)
  have hsub : ∀ l, h l ⊆ univ.biUnion u := by
    intro l
    refine subset_trans ?_ (subset_biUnion_of_mem u (mem_univ l))
    by_cases e1 : l = i
    · rw [e1, ui, hi]; exact subset_union_left
    by_cases e2 : l = j
    · rw [e2, uj]; exact subset_union_left
    by_cases e3 : l = k
    · rw [e3, uk]; exact subset_union_left
    simp [u, e1, e2, e3]
  have Eu : Ico N n ⊆ univ.biUnion u := by
    rw [← e]
    refine union_subset (union_subset ?_ ?_) ?_
    · exact subset_trans (uj ▸ subset_union_right) (subset_biUnion_of_mem u (mem_univ j))
    · exact subset_trans (uk ▸ subset_union_right) (subset_biUnion_of_mem u (mem_univ k))
    · exact subset_trans (ui ▸ subset_union_right) (subset_biUnion_of_mem u (mem_univ i))
  have h1 := card_le_card (show univ.biUnion h ∪ Ico N n ⊆ univ.biUnion u from
    union_subset (biUnion_subset.2 fun l _ => hsub l) Eu)
  have h2 : Disjoint (univ.biUnion h) (Ico N n) := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨l,-,hl⟩ := mem_biUnion.1 hz
    have : h l ⊆ range N := by
      by_cases e1 : l = i
      · rw [e1, hi]; exact hP
      · exact hG.sub _ (hh l e1)
    have := mem_range.1 (this hl)
    have := (mem_Ico.1 hz').1
    omega
  rw [card_union_of_disjoint h2, Nat.card_Ico] at h1
  have h3 := adm.cov u hu
  omega

/-- The final estimate, for a family that is close to a largest one. -/
lemma finish {ω c : ℕ} (hr : 3 ≤ r) (sN : s ≤ N) (Nn : N ≤ n) (ht : N+2 ≤ t) (nice : Nice n D)
    (adm : Adm r s n D) (adm2 : Adm 2 t n D) (hG : Adm r s N G) (mx : #G = big r s N)
    (hc : 2*N+7 ≤ c) (hω : 2^c * ω ≤ 2^n)
    (out : #(D.filter fun A => A ∩ range N ∉ G) ≤ ω) :
    2 * #D < #G * 2^(n-N) := by
  by_contra hn
  push Not at hn
  set M := 2^(n-N) with hM
  set a := fun P => #(sec N n D P) with ha
  have Mn : 2^N * M = 2^n := by rw [hM, ← pow_add]; congr 1; omega
  have GP : G ⊆ (range N).powerset := fun P hP => mem_powerset.2 (hG.sub P hP)
  have half : ∀ P, 2 * a P < M := fun P => sec_half Nn ht adm2
  have e1 : #D = ∑ P ∈ (range N).powerset \ G, a P + ∑ P ∈ G, a P := by
    rw [card_by_trace (N := N) adm.sub, ← sum_sdiff GP]
  set o := ∑ P ∈ (range N).powerset \ G, a P with ho
  have e2 : o = #(D.filter fun A => A ∩ range N ∉ G) := by
    have h1 := card_by_trace (N := N) (D := D.filter fun A => A ∩ range N ∉ G) (n := n)
      fun A hA => adm.sub A (mem_filter.1 hA).1
    have tr : ∀ P ∈ (range N).powerset, ∀ Y ⊆ Ico N n, (P ∪ Y) ∩ range N = P := by
      intro P hP Y hY
      have a1 := fun {z} (h : z ∈ P) => mem_range.1 (mem_powerset.1 hP h)
      have a2 := fun {z} (h : z ∈ Y) => mem_Ico.1 (hY h)
      ext z
      simp only [mem_inter, mem_union, mem_range]
      constructor
      · rintro ⟨h | h,h'⟩
        · exact h
        · have := a2 h; omega
      · exact fun h => ⟨Or.inl h,a1 h⟩
    rw [h1, ← sum_sdiff GP]
    have z : ∑ P ∈ G, #(sec N n (D.filter fun A => A ∩ range N ∉ G) P) = 0 := by
      refine sum_eq_zero fun P hP => card_eq_zero.2 (filter_eq_empty_iff.2 fun Y hY h => ?_)
      have := (mem_filter.1 h).2
      rw [tr P (GP hP) Y (mem_powerset.1 hY)] at this
      exact this hP
    rw [z, add_zero, ho]
    refine sum_congr rfl fun P hP => ?_
    obtain ⟨p1,p2⟩ := mem_sdiff.1 hP
    refine congrArg card (filter_congr fun Y hY => ?_)
    rw [mem_filter, tr P p1 Y (mem_powerset.1 hY)]
    exact ⟨fun h => ⟨h,p2⟩,fun h => h.1⟩
  have oω : o ≤ ω := e2 ▸ out
  -- the deficits
  have e3 : ∑ P ∈ G, (M - 2 * a P) + 2 * ∑ P ∈ G, a P = #G * M := by
    rw [mul_sum, ← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun P _ => by have := half P; omega
  have e4 : ∑ P ∈ G, (M - 2 * a P) ≤ 2 * o := by omega
  have single' : ∀ P ∈ G, M - 2 * a P ≤ 2 * o := fun P hP =>
    (single_le_sum (f := fun P => M - 2 * a P) (fun _ _ => Nat.zero_le _) hP).trans e4
  have opos : 0 < o := by
    obtain ⟨P,hP⟩ := card_pos.1 (mx ▸ big_pos sN : 0 < #G)
    have := single' P hP
    have := half P
    omega
  have Mpos : 0 < M := by positivity
  have oM : 2^(N+7) * o ≤ M := by
    have h1 : 2^(2*N+7) * o ≤ 2^n :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hc) oω).trans hω
    rw [← Mn, show 2*N+7 = N+(N+7) by ring, pow_add, mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have N7 : 2^7 ≤ 2^(N+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have large : ∀ P ∈ G, M ≤ 4 * a P := by
    intro P hP
    have h1 := single' P hP
    have h2 := Nat.mul_le_mul_right o N7
    have h3 := half P
    omega
  -- outside sections
  have small : ∀ P ∈ (range N).powerset \ G, 2^N * a P ≤ o / 2 := by
    intro P hP
    obtain ⟨p1,p2⟩ := mem_sdiff.1 hP
    obtain ⟨X,hX,Y,hY,no⟩ := outside hr sN Nn nice adm hG mx large (mem_powerset.1 p1) p2
    have key := cross (E := Ico N n) (U := sec N n D X) (V := sec N n D Y) (C := sec N n D P)
      (fun X hX => (mem_sec.1 hX).1) (fun X hX => (mem_sec.1 hX).1) (fun X hX => (mem_sec.1 hX).1)
      (fun A hA B hB => mem_sec.2 ⟨hB.trans (mem_sec.1 hA).1,
        nice.down _ (mem_sec.1 hA).2 _ (union_subset_union_right hB)⟩)
      (sec_pair Nn ht adm2) no
    rw [Nat.card_Ico] at key
    have x1 : (M:ℝ) ≤ 4 * a X := by exact_mod_cast large X hX
    have y1 : (M:ℝ) ≤ 4 * a Y := by exact_mod_cast large Y hY
    have x2 : (M:ℝ) - 2 * a X ≤ 2 * o := by
      have := single' X hX
      have h2 := half X
      have h3 : M ≤ 2 * o + 2 * a X := by omega
      have : (M:ℝ) ≤ 2 * o + 2 * a X := by exact_mod_cast h3
      linarith
    have x3 : (0:ℝ) ≤ M - 2 * a X := by
      have : (2:ℝ) * a X < M := by exact_mod_cast half X
      linarith
    have M0 : (0:ℝ) < M := by exact_mod_cast Mpos
    have MR : (2:ℝ)^(n-N) = M := by rw [hM]; push_cast; rfl
    rw [MR] at key
    change (a X:ℝ)^2 * a Y * a P ≤ (M/2 - a X)^2 * M^2 at key
    have k1 : (M/4:ℝ)^2 * (M/4) * a P ≤ (o:ℝ)^2 * M^2 := by
      calc _ ≤ (a X:ℝ)^2 * a Y * a P := by gcongr <;> linarith
        _ ≤ _ := key
        _ ≤ _ := by gcongr <;> linarith
    have k2 : (M:ℝ) * a P ≤ 64 * o^2 := by
      have : (M:ℝ)^2 * (M * a P) ≤ M^2 * (64 * o^2) := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have k3 : M * a P ≤ 64 * o^2 := by exact_mod_cast k2
    have k4 : 2^(N+7) * o * a P ≤ 64 * o^2 := (Nat.mul_le_mul_right _ oM).trans k3
    have k5 : o * (2 * (2^N * a P)) ≤ o * o := by
      have : 2^(N+7) = 64 * (2 * 2^N) := by rw [pow_add]; ring
      rw [this] at k4
      nlinarith
    have := Nat.le_of_mul_le_mul_left k5 opos
    omega
  have total : 2^N * o ≤ 2^N * (o/2) := by
    calc _ = ∑ P ∈ (range N).powerset \ G, 2^N * a P := mul_sum _ _ _
      _ ≤ ∑ _P ∈ (range N).powerset \ G, o/2 := sum_le_sum small
      _ = #((range N).powerset \ G) * (o/2) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2^N * (o/2) := by
          refine Nat.mul_le_mul_right _ ?_
          have := card_le_card (sdiff_subset (s := (range N).powerset) (t := G))
          rwa [card_powerset, card_range] at this
  have := Nat.le_of_mul_le_mul_left total (by positivity)
  omega

/-- The upper bound in complement form. -/
theorem upper (hr : 3 ≤ r) (hs : 1 ≤ s) : ∃ t₀, ∀ t ≥ t₀, ∀ n D, Adm r s n D → Adm 2 t n D →
    2 * 2^(s+r*s) * #D < big r s (s+r*s) * 2^n := by
  classical
  obtain ⟨K,hK⟩ := stability (r := r) (s := s) hr hs
  set N := s+r*s with hN
  have sN : s ≤ N := by omega
  set c := K+2*N+7 with hc
  obtain ⟨k₀,hk₀⟩ := few_poor hr c
  set k := k₀+N with hk
  refine ⟨k+2,fun t ht n D adm adm2 => ?_⟩
  have bN := big_pos (r := r) (s := s) (n := N) sN
  by_cases D0 : D = ∅
  · rw [D0, card_empty, mul_zero]; positivity
  have tn : t ≤ n := by
    obtain ⟨A,hA⟩ := ne_empty_iff_nonempty.1 D0
    have := adm2.cov (fun _ => A) fun _ => hA
    omega
  have Nn : N ≤ n := by omega
  have kn : k ≤ n := by omega
  -- pass to a stable family
  obtain ⟨D',nice,-,ad,cd,-,-⟩ := exists_nice (lower_adm adm).sub lower_down
  have a1 := ad r s (lower_adm adm)
  have a2 := ad 2 t (lower_adm adm2)
  have le : #D ≤ #D' := by rw [cd]; exact card_le_card subset_lower
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ le) ?_
  clear cd le ad
  by_contra hn
  push Not at hn
  set ω := #((range n).powerset.filter fun A => ¬ Rich r k n A) with hω
  have ωn : 2^c * ω ≤ 2^n := hk₀ k (by omega) n
  -- the traces of rich members
  set T := traces r k n D' with hT
  have T1 : Nice k T := traces_nice kn nice
  have T2 : Adm r s k T := traces_adm (by omega) hs nice a1
  have poor : #(D'.filter fun A => ¬ Rich r k n A) ≤ ω := card_le_card fun A hA =>
    mem_filter.2 ⟨mem_powerset.2 (a1.sub A (mem_filter.1 hA).1),(mem_filter.1 hA).2⟩
  have e₀ := (from_core hr hs k (by omega)).1
  rw [← hN] at e₀
  have count : 2 * #D' ≤ 2 * ω + #T * 2^(n-k) := by
    have h1 := card_filter_add_card_filter_not (s := D') (Rich r k n)
    have h2 : #(D'.filter (Rich r k n)) ≤ ∑ P ∈ T, #(sec k n D' P) := by
      have h3 := card_by_trace (N := k) (D := D'.filter (Rich r k n)) (n := n)
        fun A hA => a1.sub A (mem_filter.1 hA).1
      have TP : T ⊆ (range k).powerset := fun P hP => mem_powerset.2 (T2.sub P hP)
      rw [h3, ← sum_sdiff TP]
      have z : ∑ P ∈ (range k).powerset \ T, #(sec k n (D'.filter (Rich r k n)) P) = 0 := by
        refine sum_eq_zero fun P hP => card_eq_zero.2 (filter_eq_empty_iff.2 fun Y hY h => ?_)
        obtain ⟨p1,p2⟩ := mem_sdiff.1 hP
        obtain ⟨h4,h5⟩ := mem_filter.1 h
        exact p2 (mem_traces.2 ⟨_,h4,h5,subset_inter subset_union_left (mem_powerset.1 p1)⟩)
      rw [z, zero_add]
      refine sum_le_sum fun P _ => card_le_card fun Y hY => ?_
      obtain ⟨y1,y2⟩ := mem_sec.1 hY
      exact mem_sec.2 ⟨y1,(mem_filter.1 y2).1⟩
    have h4 : 2 * ∑ P ∈ T, #(sec k n D' P) ≤ #T * 2^(n-k) := by
      rw [mul_sum, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun P _ => (sec_half kn (by omega) a2).le
    omega
  have near : 2^K * (big r s k - #T) < 2^k := by
    have h1 : big r s N * 2^n = 2^N * (big r s k * 2^(n-k)) := by
      have : 2^n = 2^(n-k) * (2^(k-N) * 2^N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [e₀, this]; ring
    rw [h1] at hn
    have h2 : big r s k * 2^(n-k) ≤ 2 * #D' := by
      have : 2^N * (big r s k * 2^(n-k)) ≤ 2^N * (2 * #D') := by linarith
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have h3 : (big r s k - #T) * 2^(n-k) ≤ 2 * ω := by
      rw [Nat.sub_mul]; omega
    have h4 : 2^c * ((big r s k - #T) * 2^(n-k)) ≤ 2 * 2^n := by
      calc _ ≤ 2^c * (2 * ω) := Nat.mul_le_mul_left _ h3
        _ = 2 * (2^c * ω) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ ωn
    have h5 : 2^n = 2^k * 2^(n-k) := by rw [← pow_add]; congr 1; omega
    have h6 : 2^c * (big r s k - #T) ≤ 2 * 2^k := by
      rw [h5] at h4
      refine Nat.le_of_mul_le_mul_right (c := 2^(n-k)) ?_ (by positivity)
      linarith
    have h7 : 2^c = 4 * 2^K * 2^(2*N+5) := by
      rw [hc, show K+2*N+7 = 2+K+(2*N+5) by ring, pow_add, pow_add]; norm_num
    have h8 : 0 < 2^(2*N+5) := by positivity
    have h9 : 4 * 2^K ≤ 2^c := by rw [h7]; exact Nat.le_mul_of_pos_right _ h8
    have h10 := (Nat.mul_le_mul_right (big r s k - #T) h9).trans h6
    have h11 : 0 < 2^k := by positivity
    have h12 : 4 * (2^K * (big r s k - #T)) ≤ 2 * 2^k := by linarith
    omega
  obtain ⟨G,g1,g2,g3⟩ := hK k (by omega) T T1 T2 near
  have out : #(D'.filter fun A => A ∩ range N ∉ G) ≤ ω := by
    refine le_trans (card_le_card fun A hA => ?_) poor
    obtain ⟨h1,h2⟩ := mem_filter.1 hA
    refine mem_filter.2 ⟨h1,fun h => h2 ?_⟩
    have := g3 _ (mem_traces.2 ⟨A,h1,h,subset_rfl⟩)
    rwa [inter_assoc, inter_eq_right.2 (range_subset_range.2 (by omega : N ≤ k))] at this
  have fin := finish hr sN Nn (by omega) nice a1 a2 g1 g2 (by omega) ωn out
  rw [g2] at fin
  have h1 : 2^n = 2^N * 2^(n-N) := by rw [← pow_add]; congr 1; omega
  rw [h1] at hn
  have h2 : 2^N * (big r s N * 2^(n-N)) ≤ 2^N * (2 * #D') := by linarith
  have := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

end IncompatibleIntersections
