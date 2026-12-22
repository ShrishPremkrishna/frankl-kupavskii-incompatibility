module

public import IncompatibleIntersections.Extremal
public import IncompatibleIntersections.Small

/-!
# Nearly largest families

Every nearly largest admissible family that is stable under right shifts is contained in a
largest one that depends on the points of `range (s + r * s)` only.
-/

@[expose] public section

open Finset

namespace IncompatibleIntersections

variable {r s m n a p d N e : ℕ} {D S M G : Fam} {A F X : Finset ℕ}

/-- A family that contains more than half of the sets with each trace in a largest family `G`
has no member with another trace. -/
lemma rigid (hr : 3 ≤ r) (sN : s ≤ N) (Nn : N ≤ n) (nice : Nice n D) (adm : Adm r s n D)
    (hG : Adm r s N G) (mx : #G = big r s N) (close : 2^(N+1) * #(infl N n G \ D) < 2^n) :
    ∀ A ∈ D, A ∩ range N ∈ G := by
  intro A hA
  by_contra hP
  set P := A ∩ range N with hPd
  set E := Ico N n with hE
  have half : 2 * #(infl N n G \ D) < #E.powerset := by
    rw [card_powerset, hE, Nat.card_Ico]
    have h1 : 2^n = 2^N * 2^(n-N) := by rw [← pow_add]; congr 1; omega
    rw [h1, pow_succ, mul_assoc] at close
    exact Nat.lt_of_mul_lt_mul_left close
  obtain ⟨i,j,k,h,ji,ki,jk,hi,hh,hc⟩ := completion hr sN hG mx (inter_subset_right : P ⊆ _) hP
  -- completions
  have miss : ∀ X ∈ G, #(E.powerset.filter fun Y => X ∪ Y ∉ D) ≤ #(infl N n G \ D) := by
    intro X hX
    have X1 := hG.sub X hX
    have tr : ∀ Y ∈ E.powerset, (X ∪ Y) ∩ range N = X ∧ (X ∪ Y) ∩ E = Y := by
      intro Y hY
      have Y1 := mem_powerset.1 hY
      have a1 := fun {z} (h : z ∈ X) => mem_range.1 (X1 h)
      have a2 := fun {z} (h : z ∈ Y) => mem_Ico.1 (Y1 h)
      constructor
      · ext z
        simp only [mem_inter, mem_union, mem_range]
        constructor
        · rintro ⟨h | h,h'⟩
          · exact h
          · have := a2 h; omega
        · exact fun h => ⟨Or.inl h,a1 h⟩
      · ext z
        simp only [mem_inter, mem_union, hE, mem_Ico]
        constructor
        · rintro ⟨h | h,h'⟩
          · have := a1 h; omega
          · exact h
        · exact fun h => ⟨Or.inr h,a2 h⟩
    refine card_le_card_of_injOn (fun Y => X ∪ Y) (fun Y hY => ?_) (fun Y hY Z hZ e => ?_)
    · obtain ⟨h1,h2⟩ := mem_filter.1 (mem_coe.1 hY)
      refine mem_coe.2 (mem_sdiff.2 ⟨mem_infl.2 ⟨union_subset (X1.trans (range_subset_range.2 Nn))
        ((mem_powerset.1 h1).trans fun z hz => mem_range.2 (mem_Ico.1 hz).2),?_⟩,h2⟩)
      rwa [(tr Y h1).1]
    · have h1 := (mem_filter.1 (mem_coe.1 hY)).1
      have h2 := (mem_filter.1 (mem_coe.1 hZ)).1
      have e : X ∪ Y = X ∪ Z := e
      rw [← (tr Y h1).2, e, (tr Z h2).2]
  obtain ⟨Y,hY,hj,hk⟩ : ∃ Y ⊆ E, h j ∪ Y ∈ D ∧ h k ∪ (E \ Y) ∈ D := by
    by_contra hn
    push Not at hn
    have h1 : E.powerset ⊆ (E.powerset.filter fun Y => h j ∪ Y ∉ D) ∪
        (E.powerset.filter fun Y => h k ∪ Y ∉ D).image fun Y => E \ Y := by
      intro Y hY
      by_cases hD : h j ∪ Y ∈ D
      · refine mem_union_right _ (mem_image.2 ⟨E \ Y,mem_filter.2 ⟨mem_powerset.2 sdiff_subset,
          hn Y (mem_powerset.1 hY) hD⟩,Finset.sdiff_sdiff_eq_self (mem_powerset.1 hY)⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hY,hD⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    have h3 := miss _ (hh j ji)
    have h4 := (card_image_le (s := E.powerset.filter fun Y => h k ∪ Y ∉ D)
      (f := fun Y => E \ Y)).trans (miss _ (hh k ki))
    omega
  have base : ∀ l, l ≠ i → h l ∈ D := by
    intro l hl
    by_contra hn
    have h1 : E.powerset.filter (fun Y => h l ∪ Y ∉ D) = E.powerset :=
      filter_eq_self.2 fun Y _ hY => hn (nice.down _ hY _ subset_union_left)
    have h2 := miss _ (hh l hl)
    rw [h1] at h2
    omega
  classical
  let u : Fin r → Finset ℕ := fun l =>
    if l = i then A else if l = j then h j ∪ Y else if l = k then h k ∪ (E \ Y) else h l
  have ui : u i = A := by simp [u]
  have uj : u j = h j ∪ Y := by simp [u, ji]
  have uk : u k = h k ∪ (E \ Y) := by simp [u, ki, jk.symm]
  have hu : ∀ l, u l ∈ D := by
    intro l
    by_cases e1 : l = i
    · rw [e1, ui]; exact hA
    by_cases e2 : l = j
    · rw [e2, uj]; exact hj
    by_cases e3 : l = k
    · rw [e3, uk]; exact hk
    simpa [u, e1, e2, e3] using base l e1
  have hsub : ∀ l, h l ⊆ univ.biUnion u := by
    intro l
    refine subset_trans ?_ (subset_biUnion_of_mem u (mem_univ l))
    by_cases e1 : l = i
    · rw [e1, ui, hi]; exact inter_subset_left
    by_cases e2 : l = j
    · rw [e2, uj]; exact subset_union_left
    by_cases e3 : l = k
    · rw [e3, uk]; exact subset_union_left
    simp [u, e1, e2, e3]
  have Eu : E ⊆ univ.biUnion u := by
    intro z hz
    by_cases hzY : z ∈ Y
    · exact mem_biUnion.2 ⟨j,mem_univ _,by rw [uj]; exact mem_union_right _ hzY⟩
    · exact mem_biUnion.2 ⟨k,mem_univ _,by rw [uk]; exact mem_union_right _ (mem_sdiff.2 ⟨hz,hzY⟩)⟩
  have h1 := card_le_card (show univ.biUnion h ∪ E ⊆ univ.biUnion u from
    union_subset (biUnion_subset.2 fun l _ => hsub l) Eu)
  have h2 : Disjoint (univ.biUnion h) E := by
    rw [disjoint_left]
    intro z hz hz'
    obtain ⟨l,-,hl⟩ := mem_biUnion.1 hz
    have : h l ⊆ range N := by
      by_cases e1 : l = i
      · rw [e1, hi]; exact inter_subset_right
      · exact hG.sub _ (hh l e1)
    have := mem_range.1 (this hl)
    have := (mem_Ico.1 hz').1
    omega
  rw [card_union_of_disjoint h2, hE, Nat.card_Ico] at h1
  have h3 := adm.cov u hu
  omega

/-- The same for a family that is close to a subfamily of the inflation of `G`. -/
lemma rigid' {D' : Fam} (hr : 3 ≤ r) (sN : s ≤ N) (Nn : N ≤ n) (nice : Nice n D)
    (adm : Adm r s n D) (hG : Adm r s N G) (mx : #G = big r s N)
    (e₀ : 2^(n-N) * big r s N = big r s n) (sub : D' ⊆ infl N n G)
    (h1 : 2^(N+2) * (big r s n - #D') < 2^n) (h2 : 2^(N+2) * #(D' \ D) ≤ 2^n) :
    ∀ A ∈ D, A ∩ range N ∈ G := by
  refine rigid hr sN Nn nice adm hG mx ?_
  have c1 : #(infl N n G \ D) ≤ #(infl N n G \ D') + #(D' \ D) := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro A hA
    obtain ⟨a1,a2⟩ := mem_sdiff.1 hA
    by_cases h : A ∈ D'
    · exact mem_union_right _ (mem_sdiff.2 ⟨h,a2⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨a1,h⟩)
  have c2 := card_sdiff_add_card_eq_card sub
  rw [card_infl Nn hG.sub, mx, e₀] at c2
  have c3 : #(infl N n G \ D') = big r s n - #D' := by omega
  rw [c3] at c1
  have c4 := Nat.mul_le_mul_left (2^(N+2)) c1
  rw [mul_add] at c4
  have : 2^(N+2) * #(infl N n G \ D) = 2 * (2^(N+1) * #(infl N n G \ D)) := by
    rw [pow_succ 2 (N+1)]; ring
  omega

/-- Cores that can be completed by no point but not by all points of `T`. -/
lemma exceptional (nice : Nice (m+1) D) (hp : p+r = m+1) :
    #((range p).powerset.filter fun X => X ∈ D ∧ X ∪ Ico p (m+1) ∉ D) ≤ r * p.choose (p/2) := by
  classical
  let E : ℕ → Fam := fun j => (range p).powerset.filter fun X =>
    X ∪ Ico (p+j+1) (m+1) ∈ D ∧ X ∪ Ico (p+j) (m+1) ∉ D
  have cov : ((range p).powerset.filter fun X => X ∈ D ∧ X ∪ Ico p (m+1) ∉ D) ⊆
      (range r).biUnion E := by
    intro X hX
    obtain ⟨h1,h2,h3⟩ := mem_filter.1 hX
    by_contra hn
    have key : ∀ j ≤ r, X ∪ Ico (p+(r-j)) (m+1) ∈ D := by
      intro j
      induction j with
      | zero =>
        intro _
        have : Ico (p+(r-0)) (m+1) = ∅ := Ico_eq_empty (by omega)
        rw [this, union_empty]; exact h2
      | succ j ih =>
        intro hj
        by_contra h4
        refine hn (mem_biUnion.2 ⟨r-(j+1),mem_range.2 (by omega),mem_filter.2 ⟨h1,?_,h4⟩⟩)
        have := ih (by omega)
        rwa [show p+(r-j) = p+(r-(j+1))+1 by omega] at this
    have := key r le_rfl
    rw [show p+(r-r) = p by omega] at this
    exact h3 this
  refine (card_le_card cov).trans (card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _j ∈ range r, p.choose (p/2) := sum_le_sum fun j hj => ?_
    _ = _ := by simp
  have jr := mem_range.1 hj
  refine sperner_range (fun A hA => mem_powerset.1 (mem_filter.1 hA).1) ?_
  intro X hX Y hY XY
  obtain ⟨a1,-,a3⟩ := mem_filter.1 hX
  obtain ⟨b1,b2,-⟩ := mem_filter.1 hY
  by_contra ne
  obtain ⟨x,hx,hx'⟩ := exists_of_ssubset (XY.ssubset_of_ne ne)
  have b1 := mem_powerset.1 b1
  have xp := mem_range.1 (b1 hx)
  have nm : p+j ∉ Y ∪ Ico (p+j+1) (m+1) := by
    intro h
    rcases mem_union.1 h with h | h
    · have := mem_range.1 (b1 h); omega
    · have := (mem_Ico.1 h).1; omega
  refine a3 (nice.down _ (nice.right _ b2 x (mem_union_left _ hx) (p+j) nm (by omega) (by omega)) _ ?_)
  intro z hz
  rcases mem_union.1 hz with h | h
  · exact mem_mv.2 (Or.inr ⟨fun e => hx' (e ▸ h),mem_union_left _ (XY h)⟩)
  · have h' := mem_Ico.1 h
    by_cases e : z = p+j
    · exact mem_mv.2 (Or.inl e)
    · exact mem_mv.2 (Or.inr ⟨by omega,mem_union_right _ (mem_Ico.2 ⟨by omega,h'.2⟩)⟩)

/-- Stability, uniformly in the number of points. -/
theorem stability (hr : 3 ≤ r) (hs : 1 ≤ s) : ∃ K, ∀ n, s+r*s ≤ n → ∀ D, Nice n D → Adm r s n D →
    2^K * (big r s n - #D) < 2^n →
      ∃ G, Adm r s (s+r*s) G ∧ #G = big r s (s+r*s) ∧ ∀ A ∈ D, A ∩ range (s+r*s) ∈ G := by
  classical
  set N := s+r*s with hN
  have sN : s ≤ N := by omega
  obtain ⟨n₀,hn₀⟩ := middle_small (2^(N+2) * r)
  refine ⟨n₀+N+r+2,fun n => ?_⟩
  set K := n₀+N+r+2 with hK
  have NK : 2^(N+2) ≤ 2^K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have mid1 : ∀ n ≥ n₀, 2^(N+2) * n.choose (n/2) ≤ 2^n := fun n hn => by
    refine le_trans ?_ (hn₀ n hn)
    have : 2^(N+2) ≤ 2^(N+2)*r := Nat.le_mul_of_pos_right _ (by omega)
    exact Nat.mul_le_mul_right _ this
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Nn
  by_cases nK : n ≤ K
  · intro D nice adm near
    refine (from_core hr hs n Nn).2 D nice adm (le_antisymm (le_big adm) ?_)
    have h1 : 2^n ≤ 2^K := Nat.pow_le_pow_right (by norm_num) nK
    by_contra hn
    have := Nat.le_mul_of_pos_right (2^K) (show 0 < big r s n - #D by omega)
    omega
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  by_contra hfail
  -- a largest counterexample
  let bad : Fam → Prop := fun D => Nice (m+1) D ∧ Adm r s (m+1) D ∧
    2^K * (big r s (m+1) - #D) < 2^(m+1) ∧
    ¬ ∃ G, Adm r s N G ∧ #G = big r s N ∧ ∀ A ∈ D, A ∩ range N ∈ G
  let C := 2^(m+1) * (m+1) + 1
  let φ : Fam → ℕ := fun D => #D * C + ∑ A ∈ D, #A
  have hσ : ∀ D : Fam, (∀ A ∈ D, A ⊆ range (m+1)) → ∑ A ∈ D, #A < C := by
    intro D hD
    have h1 : #D ≤ 2^(m+1) := by
      have := card_le_card (show D ⊆ (range (m+1)).powerset from fun A hA =>
        mem_powerset.2 (hD A hA))
      rwa [card_powerset, card_range] at this
    calc _ ≤ ∑ _A ∈ D, (m+1) := sum_le_sum fun A hA => by
          simpa using card_le_card (hD A hA)
      _ = #D * (m+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2^(m+1) * (m+1) := Nat.mul_le_mul_right _ h1
      _ < C := Nat.lt_succ_self _
  obtain ⟨D,hD,mxφ⟩ := exists_max_image ((range (m+1)).powerset.powerset.filter bad) φ (by
    push Not at hfail
    obtain ⟨D,h1,h2,h3,h4⟩ := hfail
    refine ⟨D,mem_filter.2 ⟨mem_powerset.2 fun A hA => mem_powerset.2 (h2.sub A hA),h1,h2,h3,?_⟩⟩
    push Not
    exact h4)
  obtain ⟨-,nice,adm,near,fails⟩ := mem_filter.1 hD
  have e₀ := (from_core hr hs (m+1) Nn).1.symm
  rw [← hN] at e₀
  -- no exchange improves `D`
  have pivs : #(piv m D) ≤ m.choose (m/2) := by
    refine sperner_range (fun A hA z hz => ?_) fun A hA B hB AB =>
      piv_max nice adm.sub hA (mem_piv.1 hB).1 (mem_piv.1 hB).2.1 AB
    obtain ⟨h1,h2,-⟩ := mem_piv.1 hA
    have := mem_range.1 (adm.sub A h1 hz)
    have : z ≠ m := fun e => h2 (e ▸ hz)
    exact mem_range.2 (by omega)
  have improve : ∀ S M : Fam, S ⊆ piv m D → M ⊆ piv m D → Disjoint S M → Guard r s m D S M →
      φ (swap m D S M) ≤ φ D := by
    intro S M hS hM dis g
    by_contra hlt
    push Not at hlt
    have ad := swap_adm nice adm hS hM dis g
    obtain ⟨D',d1,d2,d3,d4,d5,d6⟩ := exists_nice ad.sub (swap_down nice adm.sub hS hM dis)
    have d6 := (d6 D nice).trans (swap_close.trans ((card_le_card hS).trans pivs))
    have φ' : φ D' = φ (swap m D S M) := by simp only [φ, d4, d5]
    have le : #D ≤ #D' := by
      by_contra h
      have h1 : #D' + 1 ≤ #D := by omega
      have h2 := Nat.mul_le_mul_right C h1
      have h3 := hσ D' d2
      have h4 : φ D' < φ D := by
        simp only [φ]
        rw [add_mul, one_mul] at h2
        omega
      omega
    have near' : 2^K * (big r s (m+1) - #D') < 2^(m+1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) near
    have nb : ¬ bad D' := fun h => by
      have := mxφ D' (mem_filter.2 ⟨mem_powerset.2 fun A hA => mem_powerset.2 (d2 A hA),h⟩)
      omega
    have : ∃ G, Adm r s N G ∧ #G = big r s N ∧ ∀ A ∈ D', A ∩ range N ∈ G := by
      by_contra h
      exact nb ⟨d1,d3 r s ad,near',h⟩
    obtain ⟨G,g1,g2,g3⟩ := this
    refine fails ⟨G,g1,g2,rigid' (D' := D') hr sN Nn nice adm g1 g2 e₀
      (fun A hA => mem_infl.2 ⟨d2 A hA,g3 A hA⟩) ?_ ?_⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ NK) near'
    · have h1 := Nat.mul_le_mul_left (2^(N+2)) d6
      have h2 := mid1 m (by omega)
      have h3 : 2^m ≤ 2^(m+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  have bal : Balanced r s m D := by
    intro S M hS hM dis g
    by_contra h
    have h1 := improve S M hS hM dis g
    have h2 := swap_card (D := D) hS hM
    have h3 : (#D+1)*C ≤ #(swap m D S M) * C := Nat.mul_le_mul_right C (by omega)
    have h4 := hσ D adm.sub
    simp only [φ] at h1
    rw [add_mul, one_mul] at h3
    omega
  -- all pivots have the same size
  set L := sized m D fun c => r*c+s < m+1 with hL
  set U := sized m D fun c => m+1 < r*c+s with hU
  have Lp : L ⊆ piv m D := filter_subset _ _
  have Up : U ⊆ piv m D := filter_subset _ _
  have dis : Disjoint L U := sized_disj
  have g1 : Guard r s m D U L := sized_guard_lt nice adm
  have g2 : Guard r s m D L U := sized_guard_gt nice adm
  have c1 := bal U L Up Lp dis.symm g1
  have c2 := bal L U Lp Up dis g2
  have U0 : #U = 0 := by
    by_contra h
    have h1 := improve U L Up Lp dis.symm g1
    have h2 := swap_card (D := D) Up Lp
    have h3 := swap_sum (D := D) Up Lp
    have h4 : #(swap m D U L) = #D := by omega
    simp only [φ, h4] at h1
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h3
    have h5 : #U * (m+1) ≤ r * ∑ A ∈ U, #A + s * #U := by
      have : ∑ _A ∈ U, (m+1) ≤ ∑ A ∈ U, (r*#A+s) := sum_le_sum fun A hA => (mem_sized.1 hA).2.le
      rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at this
      linarith
    have h6 : r * ∑ A ∈ L, #A + s * #L ≤ #L * (m+1) := by
      have : ∑ A ∈ L, (r*#A+s) ≤ ∑ _A ∈ L, (m+1) := sum_le_sum fun A hA => (mem_sized.1 hA).2.le
      rw [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at this
      linarith
    have h7 : #L = #U := by omega
    rw [h7] at h6
    have h8 : ∑ A ∈ L, #A ≤ ∑ A ∈ U, #A :=
      Nat.le_of_mul_le_mul_left (show r * _ ≤ r * _ by omega) (by omega)
    omega
  have L0 : #L = 0 := by omega
  have size : ∀ F ∈ piv m D, r*#F+s = m+1 := by
    intro F hF
    have h1 : ¬ (r*#F+s < m+1) := fun h => by
      have : 0 < #L := card_pos.2 ⟨F,mem_sized.2 ⟨hF,h⟩⟩
      omega
    have h2 : ¬ (m+1 < r*#F+s) := fun h => by
      have : 0 < #U := card_pos.2 ⟨F,mem_sized.2 ⟨hF,h⟩⟩
      omega
    omega
  have Nm : N ≤ m := by omega
  -- there are pivots
  by_cases ne : piv m D = ∅
  · obtain ⟨c1,c2,c3,c4⟩ := cut_spec (by omega) nice adm ne
    have e₁ := (from_core hr hs m Nm).1
    rw [← hN] at e₁
    have e₂ : big r s (m+1) = 2 * big r s m := by
      rw [← e₀, e₁, show m+1-N = m-N+1 by omega, pow_succ]; ring
    have near' : 2^K * (big r s m - #(cut m D)) < 2^m := by
      rw [e₂, c3, ← Nat.mul_sub, pow_succ 2 m, mul_comm (2^m) 2, mul_left_comm] at near
      exact Nat.lt_of_mul_lt_mul_left near
    obtain ⟨G,g1,g2,g3⟩ := ih m (by omega) Nm _ c1 c2 near'
    refine fails ⟨G,g1,g2,fun A hA => ?_⟩
    have := g3 _ (c4 A hA)
    rwa [erase_inter, erase_eq_of_notMem] at this
    intro h
    have := mem_range.1 (mem_inter.1 h).2
    omega
  obtain ⟨F₀,h₀⟩ := ne_empty_iff_nonempty.1 ne
  obtain ⟨d,hd⟩ : ∃ d, #F₀ = d := ⟨_,rfl⟩
  have d₀ := size F₀ h₀
  rw [hd] at d₀
  have ds : s < d := by
    by_contra h
    have := Nat.mul_le_mul_left r (show d ≤ s by omega)
    omega
  have size' : ∀ F ∈ piv m D, #F = d := by
    intro F hF
    have := size F hF
    exact Nat.eq_of_mul_eq_mul_left (show 0 < r by omega) (by omega)
  obtain ⟨p,hp⟩ : ∃ p, p + r = m+1 := ⟨m+1-r,by omega⟩
  have Np : N ≤ p := by omega
  have e₁ := (from_core hr hs p Np).1
  rw [← hN] at e₁
  have e₂ : big r s (m+1) = 2^r * big r s p := by
    rw [← e₀, e₁, ← mul_assoc, ← pow_add]; congr 2; omega
  have p2 : 2^(m+1) = 2^r * 2^p := by rw [← pow_add]; congr 1; omega
  have rpos : 0 < 2^r := by positivity
  -- every projection is smaller than average
  have less : ∀ V ⊆ Ico p (m+1), 2^r * #(proj p m d D V) < #D := by
    intro V hV
    by_contra hge
    push Not at hge
    have a1 := proj_adm nice adm d₀ hp (by omega) hV
    have a2 := lower_adm a1
    obtain ⟨A',b1,b2,b3,b4,-,b6⟩ := exists_nice a2.sub lower_down
    have b5 : #(proj p m d D V) ≤ #A' := by rw [b4]; exact card_le_card subset_lower
    have near' : 2^K * (big r s p - #A') < 2^p := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2^r) ?_
      rw [← p2]
      refine lt_of_le_of_lt ?_ near
      rw [e₂, mul_left_comm]
      refine Nat.mul_le_mul_left _ ?_
      rw [Nat.mul_sub]
      have := Nat.mul_le_mul_left (2^r) b5
      omega
    obtain ⟨G,g1,g2,g3⟩ := ih p (by omega) Np A' b1 (b3 r s a2) near'
    let B : Fam := (range p).powerset.filter fun X => X ∪ Ico p (m+1) ∈ D
    have nB : Nice p B := by
      refine ⟨fun X hX Y hY => ?_,fun X hX x hx y hy xy yp => ?_⟩
      · obtain ⟨h1,h2⟩ := mem_filter.1 hX
        exact mem_filter.2 ⟨mem_powerset.2 (hY.trans (mem_powerset.1 h1)),
          nice.down _ h2 _ (union_subset_union_left hY)⟩
      · obtain ⟨h1,h2⟩ := mem_filter.1 hX
        have h1 := mem_powerset.1 h1
        have xp := mem_range.1 (h1 hx)
        refine mem_filter.2 ⟨mem_powerset.2 (mv_sub h1 yp),nice.down _ (nice.right _ h2 x
          (mem_union_left _ hx) y (fun h => ?_) xy (by omega)) _ ?_⟩
        · rcases mem_union.1 h with h | h
          · exact hy h
          · have := (mem_Ico.1 h).1; omega
        · intro z hz
          rcases mem_union.1 hz with h | h
          · rcases mem_mv.1 h with h | h
            · exact mem_mv.2 (Or.inl h)
            · exact mem_mv.2 (Or.inr ⟨h.1,mem_union_left _ h.2⟩)
          · have := (mem_Ico.1 h).1
            exact mem_mv.2 (Or.inr ⟨by omega,mem_union_right _ h⟩)
    have cB : #(A' \ B) ≤ r * p.choose (p/2) := by
      refine (b6 B nB).trans (le_trans (card_le_card ?_) (exceptional nice hp))
      intro X hX
      obtain ⟨h1,h2⟩ := mem_sdiff.1 hX
      have h3 := a2.sub X h1
      obtain ⟨Y,h4,h5⟩ := mem_lower.1 h1
      exact mem_filter.2 ⟨mem_powerset.2 h3,nice.down _ (proj_mem nice h4) _ h5,
        fun h => h2 (mem_filter.2 ⟨mem_powerset.2 h3,h⟩)⟩
    refine fails ⟨G,g1,g2,rigid hr sN Nn nice adm g1 g2 ?_⟩
    have i1 : infl N (m+1) G \ D ⊆ infl p (m+1) (infl N p G \ B) := by
      intro A hA
      obtain ⟨h1,h2⟩ := mem_sdiff.1 hA
      obtain ⟨h3,h4⟩ := mem_infl.1 h1
      refine mem_infl.2 ⟨h3,mem_sdiff.2 ⟨mem_infl.2 ⟨inter_subset_right,?_⟩,fun h => h2 ?_⟩⟩
      · rwa [inter_assoc, inter_eq_right.2 (range_subset_range.2 Np)]
      · refine nice.down _ (mem_filter.1 h).2 _ ?_
        rw [← core_union (p := p) h3]
        refine union_subset_union ?_ inter_subset_right
        rw [core_union (p := p) h3]
    have i2 := card_le_card i1
    rw [card_infl (by omega) (fun A hA => (mem_infl.1 (mem_sdiff.1 hA).1).1),
      show m+1-p = r by omega] at i2
    have i3 : #(infl N p G \ B) ≤ #(infl N p G \ A') + #(A' \ B) := by
      refine (card_le_card ?_).trans (card_union_le _ _)
      intro A hA
      obtain ⟨a1,a2⟩ := mem_sdiff.1 hA
      by_cases h : A ∈ A'
      · exact mem_union_right _ (mem_sdiff.2 ⟨h,a2⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨a1,h⟩)
    have i4 := card_sdiff_add_card_eq_card
      (show A' ⊆ infl N p G from fun A hA => mem_infl.2 ⟨b2 A hA,g3 A hA⟩)
    rw [card_infl Np g1.sub, g2, ← e₁] at i4
    have i5 : #(infl N p G \ A') = big r s p - #A' := by omega
    rw [i5] at i3
    have i6 : 2^(N+2) * (big r s p - #A') < 2^p :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ NK) near'
    have i7 : 2^(N+2) * (r * p.choose (p/2)) ≤ 2^p := by
      rw [← mul_assoc]; exact hn₀ p (by omega)
    have i8 : 2^(N+2) * #(infl N p G \ B) < 2 * 2^p := by
      have h1 := Nat.mul_le_mul_left (2^(N+2)) i3
      have h2 := Nat.mul_le_mul_left (2^(N+2)) cB
      rw [mul_add] at h1
      omega
    have i9 : 2^(N+1) * #(infl N p G \ B) < 2^p := by
      have : 2^(N+2) = 2 * 2^(N+1) := by rw [pow_succ]; ring
      rw [this, mul_assoc] at i8
      exact Nat.lt_of_mul_lt_mul_left i8
    calc _ ≤ 2^(N+1) * (2^r * #(infl N p G \ B)) := Nat.mul_le_mul_left _ i2
      _ = 2^r * (2^(N+1) * #(infl N p G \ B)) := by ring
      _ < 2^r * 2^p := Nat.mul_lt_mul_of_pos_left i9 rpos
      _ = 2^(m+1) := p2.symm
  have total : ∑ V ∈ (Ico p (m+1)).powerset, #(proj p m d D V) < #D := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2^r) ?_
    rw [mul_sum]
    calc _ < ∑ _V ∈ (Ico p (m+1)).powerset, #D :=
          sum_lt_sum_of_nonempty ⟨∅,empty_mem_powerset _⟩ fun V hV => less V (mem_powerset.1 hV)
      _ = 2^r * #D := by
          rw [sum_const, card_powerset, Nat.card_Ico, show m+1-p = r by omega, smul_eq_mul]
  obtain ⟨-,u2⟩ := uniform nice adm hr d₀ hp (by omega) (by omega) size' bal total.le
  have u3 := u2 p (mem_Ico.2 ⟨le_rfl,by omega⟩)
  have u4 : #((high p m D).filter fun W => p ∈ W) ≤ #(high p m D) :=
    card_le_card (filter_subset _ _)
  have := proj_card (p := p) nice adm.sub (by omega) size'
  omega

end IncompatibleIntersections
