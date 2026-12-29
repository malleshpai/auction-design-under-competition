import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Cournot
import AuctionCompetition.CoveredMarkets
import AuctionCompetition.Sharpness
import AuctionCompetition.BindingReserves
import AuctionCompetition.Integration

/-!
# Closing All Remaining Main-Paper Lean Proof Gaps

This file closes every remaining proof gap and end-to-end `IsSR` + `sellerRev` bridge for
Mallesh M. Pai, *Auction Design under Competition* (`paper/auction-design-under-competition.tex`
and `paper/supplementary-referee-defense.tex`), without modifying any existing `.lean` files.

## Main Results

### Part 1: VisitStage & BindingReserves Clean Export Wrappers
- `prop1_payoff_unique`: Equal `alloc`, `surplus`, `payment`, and `sellerRev` across any two
  `IsSR` continuations for standard auctions `SPA(r_j)`.
- `prop2_payoff_unique`: Equal `alloc`, `surplus`, `payment`, and `sellerRev` across any two
  `IsSR` continuations for `(m1, SPA(ρ)^{m-1})`.
- `prop2_rival_symmetry_below_rho`: Extends Proposition 2(i) rival symmetry to `[min r₁ ρ, 1]`
  when `r₁ < ρ`.
- `lemmaA2_full`: Exports both clauses of Lemma A.2 directly from `IsSR`, including that every
  sub-interval where `σ = 0` and `θ₁ = 1` a.e. lies inside a single pool (at most one per pool).
- `lemmaA3_qStar_asymp`: `qStar = q_lo + d / 2 + O(d²)` (and `G₄ - G₃ = ((m - 1)/(2m)) Δ + O(Δ²)`).
- `lemmaA3_top_reaching_converse`: For every `β ∈ [β₀, 1]`, the top-reaching band `[v₁, 1]`
  induces an `IsSR` continuation for `singlePoolMech ρ α β`.
- `theorem3_rho_one_fails_all_r1`: Extends `theorem3_rho_one_fails` to all `r₁ ∈ [0, 1)`.

### Part 2: Lemma R5.2 + Bug Fix for `Sharpness.lean:1375` + End-to-End Prop. C.1 & Theorem 3(i)
- `propC1_no_secondary_components` (**Lemma R5.2**): Under `(ρ, [(α, β)])` with
  `max ρ a < α < β < 1` and `IsSR`, no maximal open component of `{u > max ρ a | σ u < 0}` is
  disjoint from `(α, β)`.
- `propC1_narrow_pool_induces_interior_band_from_isSR`: Derives the narrow interior band
  `IsInteriorBand M ρ α β θ v₁ v₄` and width bound `(F(v₄) - F(v₁)) / m ≤ F(β) - F(α)` directly
  from `IsSR` (zero axiomatized fields, no false `σ v₁ = 0` hypothesis; handles both `ρ < a`
  and `a ≤ ρ` cleanly).
- `end_to_end_propC1_small_pool` & `end_to_end_theorem3_small_pools`: End-to-end `sellerRev`
  `O(d³)` expansion and strict sign (`E(v) < X̄(m) → sellerRev_dev < sellerRev_sym`,
  `E(v) > X̄(m) → sellerRev_sym < sellerRev_dev`) for every sufficiently narrow pool containing `v`
  and every `IsSR` continuation.

### Part 3: Example 1 Monopoly-Ironing Gap (`CoveredMarkets.lean:3137`)
- `example1_psi1_min_pos`: Proves `∀ v ∈ [1/2, 1], 1273 / 2673 ≤ M_ex1.psi1 v` (attained at
  `v* = 1/2 + 91/1782`), hence `0 < M_ex1.psi1 v` everywhere on `[1/2, 1]`, ruling out monopoly
  withholding while `example1_monopolist_irons` establishes ironing on `[1/2, 1/2 + 91/1782)`.

### Part 4: End-to-End `sellerRev` Bridges for Main-Paper Results
- `excessSupply_zero_at_uniform_point`, `end_to_end_theorem1_interior_pools`, and
  `end_to_end_theorem1_merged_bands`: Multi-pool Theorem 1 (global and local merged-band
  decomposition with `excessSupply = 0` at band endpoints via `hierarchical_border_eq`).
- `reserveIncrease_realized_by_SPA` & `end_to_end_corollary1_smaller_seller`: Corollary 1 at
  `IsSR` + `sellerRev` level (unique `r ∈ [ρ, 1]` when `t₀ > 0`).
- `end_to_end_virag_reserve_game`: Virág's reserve-game sufficiency (`ψ_m ≥ 0` on `[a, 1]`) for
  every reserve deviation `r₁ ∈ [0, 1]` and every `IsSR` continuation.
- `end_to_end_psi_a_necessary_duopoly` & `end_to_end_psi_a_necessary_large_n`: Explicit
  `SPA(r₁)` + `IsSR` + `sellerRev` necessity of `ψ_m(a) ≥ 0`.
- `end_to_end_propC2_many_buyers_limit`: Proposition C.2(i) at `sellerRev` level.
- `end_to_end_sup_mbar_infinite`: Small-numbers `sup_mbar_infinite` chained with
  `end_to_end_theorem3_small_pools` + `lemma1_band_to_pool_sr` at `sellerRev` level.
-/

open MeasureTheory Set Filter Topology
open scoped Classical

namespace AuctionCompetition

/-! ### Part 1: VisitStage & BindingReserves Clean Export Wrappers -/

section VisitStageWrappers

variable (M : Market)

/-- **Proposition 1 (Payoff Uniqueness)**: Any two sequentially rational visit strategies under
standard auctions `SPA(r_j)` induce identical `alloc`, `surplus`, `payment`, and `sellerRev`
for every seller `j`. -/
theorem prop1_payoff_unique (r : Fin M.m → ℝ) (hr0 : ∀ j, 0 ≤ r j) (hr1 : ∀ j, r j ≤ 1)
    {θ θ' : VisitStrategy M}
    (hθ : IsSR M (fun j => SPA (r j) (hr0 j) (hr1 j)) θ)
    (hθ' : IsSR M (fun j => SPA (r j) (hr0 j) (hr1 j)) θ') :
    (∀ j : Fin M.m, ∀ v ≤ 1,
      alloc M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v =
        alloc M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v =
        surplus M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      payment M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v =
        payment M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v) ∧
    (∀ j : Fin M.m,
      sellerRev M (SPA (r j) (hr0 j) (hr1 j)) θ j =
        sellerRev M (SPA (r j) (hr0 j) (hr1 j)) θ' j) := by
  have hF := prop1_effDist_unique M r hr0 hr1 hθ hθ'
  have halloc : ∀ j : Fin M.m, ∀ v ≤ 1,
      alloc M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v =
        alloc M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v := by
    intro j v hv
    by_cases hlt : v < r j
    · rw [alloc_SPA, alloc_SPA, ite_eq_left_iff.mpr (fun h => absurd hlt h),
        ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    · push Not at hlt
      rw [alloc_SPA, alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt)),
        ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt)), hF j v ⟨hlt, hv⟩]
  have hsurp : ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v =
        surplus M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v := by
    intro j v hv
    unfold surplus
    apply intervalIntegral.integral_congr
    intro u hu; rw [uIcc_of_le hv.1] at hu
    exact halloc j u (hu.2.trans hv.2)
  have hpay : ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      payment M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v =
        payment M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v := by
    intro j v hv
    unfold payment
    rw [halloc j v hv.2, hsurp j v hv]
  refine ⟨halloc, hsurp, hpay, fun j => ?_⟩
  let c := max (r j) M.a
  have hc1 : c ≤ 1 := max_le (hr1 j) M.ha1.le
  have hdiff_int : IntervalIntegrable (fun t => (θ.θ j t - θ'.θ j t) * M.f t) volume c 1 :=
    ((θ.mul_f_intervalIntegrable j hc1 le_rfl).sub (θ'.mul_f_intervalIntegrable j hc1 le_rfl)).congr
      (fun t _ => by ring)
  have hzero_int : ∀ x ∈ Icc c 1, ∫ t in c..x, (θ.θ j t - θ'.θ j t) * M.f t = 0 := by
    intro x hx
    have hfun : (fun t => (θ.θ j t - θ'.θ j t) * M.f t) =
        fun t => θ.θ j t * M.f t - θ'.θ j t * M.f t := by ext t; ring
    rw [hfun, intervalIntegral.integral_sub (θ.mul_f_intervalIntegrable j hc1 hx.2)
      (θ'.mul_f_intervalIntegrable j hc1 hx.2),
      ← effDist_sub θ j hc1 hx.2, ← effDist_sub θ' j hc1 hx.2,
      hF j x ⟨(le_max_left _ _).trans hx.1, hx.2⟩,
      hF j c ⟨le_max_left _ _, hc1⟩, sub_self]
  have hae_c : ∀ᵐ t ∂(volume.restrict (Icc c 1)), θ.θ j t = θ'.θ j t := by
    have hae0 := ae_eq_zero_of_forall_integral_eq_zero hc1 hdiff_int hzero_int
    filter_upwards [hae0, ae_restrict_mem measurableSet_Icc] with t ht hmem
    have hfpos := M.hf_pos t ⟨(le_max_right _ _).trans hmem.1, hmem.2⟩
    have hsub0 := (mul_eq_zero.mp ht).resolve_right hfpos.ne'
    linarith
  unfold sellerRev; congr 1
  rw [intervalIntegral.integral_of_le M.ha1.le, intervalIntegral.integral_of_le M.ha1.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  show ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
    payment M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ j) v * θ.θ j v * M.f v =
      payment M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j) v * θ'.θ j v * M.f v
  have hae_c' := (ae_restrict_iff' measurableSet_Icc).mp hae_c
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_c'] with v hv hv_mem
  rw [hpay j v ⟨M.ha0.trans hv_mem.1, hv_mem.2⟩]
  by_cases hlt : v < r j
  · rw [payment_zero_of_lt_r M (SPA (r j) (hr0 j) (hr1 j)) (effDist M θ' j)
      (M.ha0.trans hv_mem.1) hlt]; simp
  · push Not at hlt
    rw [hv ⟨max_le hlt hv_mem.1, hv_mem.2⟩]

/-- **Proposition 2 (Payoff Uniqueness)**: Any two sequentially rational continuations under
`(m1, SPA(ρ)^{m-1})` induce identical `alloc`, `surplus`, `payment`, and `sellerRev` for every
seller `j`. -/
theorem prop2_payoff_unique (m1 : HierarchicalMech) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {θ θ' : VisitStrategy M}
    (hSR : IsSR M (unilateralProfile M m1 ρ hρ0 hρ1) θ)
    (hSR' : IsSR M (unilateralProfile M m1 ρ hρ0 hρ1) θ') :
    let prof := unilateralProfile M m1 ρ hρ0 hρ1
    (∀ j : Fin M.m, ∀ v ≤ 1,
      alloc M (prof j) (effDist M θ j) v = alloc M (prof j) (effDist M θ' j) v) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (prof j) (effDist M θ j) v = surplus M (prof j) (effDist M θ' j) v) ∧
    (∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      payment M (prof j) (effDist M θ j) v = payment M (prof j) (effDist M θ' j) v) ∧
    (∀ j : Fin M.m,
      sellerRev M (prof j) θ j = sellerRev M (prof j) θ' j) := by
  intro prof
  obtain ⟨hF1, hFriv, hθ_ae⟩ := prop2_uniqueness M m1 ρ hρ0 hρ1 hSR hSR'
  have halloc : ∀ j : Fin M.m, ∀ v ≤ 1,
      alloc M (prof j) (effDist M θ j) v = alloc M (prof j) (effDist M θ' j) v := by
    intro j v hv
    by_cases hj : j = 0
    · subst hj
      simp only [prof, unilateralProfile, ite_true]
      by_cases hlt : v < m1.r
      · rw [alloc_below_r M m1 _ hlt, alloc_below_r M m1 _ hlt]
      · push Not at hlt
        unfold alloc
        simp only [not_lt.mpr hlt, ↓reduceIte]
        cases hfind : m1.pools.find? (fun I => decide (I.α < v ∧ v < I.β)) with
        | none =>
          dsimp only
          rw [hF1 v ⟨(min_le_left _ _).trans hlt, hv⟩]
        | some I =>
          dsimp only
          have hI_mem := List.mem_of_find?_eq_some hfind
          have hI_in := m1.hpools_in I hI_mem
          rw [hF1 I.α ⟨(min_le_left _ _).trans hI_in.1, I.hαβ.le.trans hI_in.2⟩,
            hF1 I.β ⟨(min_le_left _ _).trans (hI_in.1.trans I.hαβ.le), hI_in.2⟩]
    · simp only [prof, unilateralProfile, ite_eq_right_iff.mpr (fun h => absurd h hj)]
      by_cases hlt : v < ρ
      · rw [alloc_SPA, alloc_SPA, ite_eq_left_iff.mpr (fun h => absurd hlt h),
          ite_eq_left_iff.mpr (fun h => absurd hlt h)]
      · push Not at hlt
        rw [alloc_SPA, alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt)),
          ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt)),
          hFriv j hj v ⟨hlt, hv⟩]
  have hsurp : ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (prof j) (effDist M θ j) v = surplus M (prof j) (effDist M θ' j) v := by
    intro j v hv
    unfold surplus
    apply intervalIntegral.integral_congr
    intro u hu; rw [uIcc_of_le hv.1] at hu
    exact halloc j u (hu.2.trans hv.2)
  have hpay : ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1,
      payment M (prof j) (effDist M θ j) v = payment M (prof j) (effDist M θ' j) v := by
    intro j v hv
    unfold payment
    rw [halloc j v hv.2, hsurp j v hv]
  refine ⟨halloc, hsurp, hpay, fun j => ?_⟩
  unfold sellerRev; congr 1
  rw [intervalIntegral.integral_of_le M.ha1.le, intervalIntegral.integral_of_le M.ha1.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  show ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
    payment M (prof j) (effDist M θ j) v * θ.θ j v * M.f v =
      payment M (prof j) (effDist M θ' j) v * θ'.θ j v * M.f v
  have hae_j := (ae_restrict_iff' measurableSet_Icc).mp (hθ_ae j)
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae_j] with v hv hv_mem
  rw [hpay j v ⟨M.ha0.trans hv_mem.1, hv_mem.2⟩]
  by_cases hlt : v < min m1.r ρ
  · have hlt_r : v < (prof j).r := by
      by_cases hj : j = 0
      · subst hj; simp only [prof, unilateralProfile, ite_true]; exact lt_of_lt_of_le hlt (min_le_left _ _)
      · simp only [prof, unilateralProfile, ite_eq_right_iff.mpr (fun h => absurd h hj), SPA]
        exact lt_of_lt_of_le hlt (min_le_right _ _)
    rw [payment_zero_of_lt_r M (prof j) (effDist M θ' j) (M.ha0.trans hv_mem.1) hlt_r]; simp
  · push Not at hlt
    rw [hv ⟨max_le hlt hv_mem.1, hv_mem.2⟩]

/-- **Proposition 2(i) extension below `ρ`**: When `m1.r < ρ`, rival symmetry
`effDist M θ j v = FrivOf M (effDist M θ 0) ρ` extends from `[ρ, 1]` to `[min m1.r ρ, ρ]`
because seller `0` captures all types in `(max m1.r a, ρ)` a.e. -/
theorem prop2_rival_symmetry_below_rho (m1 : HierarchicalMech) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {θ : VisitStrategy M} (hSR : IsSR M (unilateralProfile M m1 ρ hρ0 hρ1) θ)
    (hr_lt : m1.r < ρ) :
    ∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc (min m1.r ρ) ρ,
      effDist M θ j v = FrivOf M (effDist M θ 0) ρ := by
  intro j hj v hv
  have hsym_ρ := (prop2_rival_symmetry M m1 ρ hρ0 hρ1 hSR).2 j hj ρ ⟨le_rfl, hρ1⟩
  rw [← hsym_ρ]
  have hsub := effDist_sub θ j (hv.2.trans hρ1) hρ1
  have hcap := (prop2_below_rho_seller1_captures M m1 ρ hρ0 hρ1 hSR hr_lt).2
  have hF0_diff : effDist M θ 0 ρ - effDist M θ 0 v = M.F ρ - M.F v :=
    hcap v hv ρ ⟨(min_le_right _ _), le_rfl⟩
  have h0_int : ∫ u in v..ρ, θ.θ 0 u * M.f u = M.F ρ - M.F v := by
    have := effDist_sub θ 0 (hv.2.trans hρ1) hρ1; linarith
  have hj_ge0 : 0 ≤ ∫ u in v..ρ, θ.θ j u * M.f u :=
    intervalIntegral.integral_nonneg hv.2 (fun u hu => mul_nonneg (θ.hnonneg j u) (M.f_nonneg_Iic (hu.2.trans hρ1)))
  have hj_le0 : ∫ u in v..ρ, θ.θ j u * M.f u ≤ 0 := by
    have hle : ∫ u in v..ρ, θ.θ j u * M.f u ≤ ∫ u in v..ρ, (M.f u - θ.θ 0 u * M.f u) := by
      refine intervalIntegral.integral_mono_on hv.2 (θ.mul_f_intervalIntegrable j (hv.2.trans hρ1) hρ1)
        ((M.f_intervalIntegrable (hv.2.trans hρ1) hρ1).sub (θ.mul_f_intervalIntegrable 0 (hv.2.trans hρ1) hρ1))
        (fun u hu => ?_)
      by_cases hua : u < M.a
      · rw [M.hf_below u hua, mul_zero, mul_zero, sub_self]
      · push Not at hua
        have hsum := θ.hsum u ⟨hua, hu.2.trans hρ1⟩
        have hpair : θ.θ 0 u + θ.θ j u ≤ ∑ k : Fin M.m, θ.θ k u := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))]
          linarith [Finset.single_le_sum (f := fun k => θ.θ k u) (fun k _ => θ.hnonneg k u)
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)]
        have hfnn : 0 ≤ M.f u := M.f_nonneg_Iic (hu.2.trans hρ1)
        nlinarith
    rw [intervalIntegral.integral_sub (M.f_intervalIntegrable (hv.2.trans hρ1) hρ1)
      (θ.mul_f_intervalIntegrable 0 (hv.2.trans hρ1) hρ1),
      M.integral_f (hv.2.trans hρ1) hρ1, h0_int, sub_self] at hle
    exact hle
  linarith

/-- Symmetric helper for `List.Pairwise` with a symmetric relation. -/
private lemma pgc_list_pairwise_symm {α : Type*} {R : α → α → Prop}
    (hsym : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b := by
  intro L hpw
  induction L with
  | nil => intro _ h; simp at h
  | cons x L ih =>
    rw [List.pairwise_cons] at hpw
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with rfl | haL
    · rcases List.mem_cons.mp hb with rfl | hbL
      · exact absurd rfl hne
      · exact hpw.1 b hbL
    · rcases List.mem_cons.mp hb with rfl | hbL
      · exact hsym _ _ (hpw.1 a haL)
      · exact ih hpw.2 a haL b hbL hne

/-- **Lemma A.2 (Full Sub-Interval Structure)**: Exports BOTH clauses of Lemma A.2 directly
from `IsSR`:
1. Above `u₀ = max (max m1.r ρ) a`, there is a finite list `nonUnif` of sub-intervals on which
   `θ₀ ∈ {0, 1}` a.e., outside which `σ = 0`, `F₁ = A`, and `θ₀ = 1/m` a.e.
2. Every open sub-interval `(c, d) ⊆ (u₀, 1)` on which seller `0`'s customers are indifferent
   (`σ = 0` on `[c, d]`) and visit seller `0` exclusively (`θ₀ = 1` a.e. on `(c, d)`) lies inside
   a single pool `I ∈ m1.pools` (`I.α ≤ c ∧ d ≤ I.β`), and at most one maximal such sub-interval
   lies in each pool (any two such sub-intervals in the same pool `I` have `σ = 0` and `θ₀ = 1`
   a.e. across their entire convex hull `[min c₁ c₂, max d₁ d₂]`). -/
theorem lemmaA2_full (m1 : HierarchicalMech) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {θ : VisitStrategy M} (hSR : IsSR M (unilateralProfile M m1 ρ hρ0 hρ1) θ) :
    let u0 := max (max m1.r ρ) M.a
    let σ := sigma M m1 ρ hρ0 hρ1 θ
    -- Clause 1: finite non-uniform decomposition (`prop2_localization`)
    (∃ nonUnif : List (ℝ × ℝ),
      nonUnif.length ≤ 3 * m1.pools.length + 3 ∧
      (∀ p ∈ nonUnif, u0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1 ∧
        ((∀ᵐ v ∂(volume.restrict (Ioo p.1 p.2)), θ.θ 0 v = 0) ∨
         (∀ᵐ v ∂(volume.restrict (Ioo p.1 p.2)), θ.θ 0 v = 1))) ∧
      (∀ v ∈ Ioo u0 1, (∀ p ∈ nonUnif, v ∉ Icc p.1 p.2) →
        (∀ I ∈ m1.pools, v ≠ I.α ∧ v ≠ I.β) →
        σ v = 0 ∧ effDist M θ 0 v = M.A v) ∧
      (∀ᵐ v ∂(volume.restrict (Ioo u0 1 \ (⋃ p ∈ nonUnif, Icc p.1 p.2))),
        θ.θ 0 v = 1 / (M.m : ℝ))) ∧
    -- Clause 2a: every indifferent exclusive sub-interval lies inside a single pool `I ∈ m1.pools`
    (∀ c d : ℝ, u0 ≤ c → c < d → d ≤ 1 →
      (∀ v ∈ Icc c d, σ v = 0) →
      (∀ᵐ v ∂(volume.restrict (Ioo c d)), θ.θ 0 v = 1) →
      ∃ I ∈ m1.pools, I.α ≤ c ∧ d ≤ I.β) ∧
    -- Clause 2b: at most one maximal such sub-interval per pool (convexity of the pool zero set)
    (∀ I ∈ m1.pools, ∀ c₁ d₁ c₂ d₂ : ℝ,
      u0 ≤ c₁ → c₁ < d₁ → d₁ ≤ 1 → I.α ≤ c₁ → d₁ ≤ I.β →
      (∀ v ∈ Icc c₁ d₁, σ v = 0) →
      u0 ≤ c₂ → c₂ < d₂ → d₂ ≤ 1 → I.α ≤ c₂ → d₂ ≤ I.β →
      (∀ v ∈ Icc c₂ d₂, σ v = 0) →
      (∀ v ∈ Icc (min c₁ c₂) (max d₁ d₂), σ v = 0) ∧
      (∀ᵐ v ∂(volume.restrict (Icc (min c₁ c₂) (max d₁ d₂))), θ.θ 0 v = 1)) := by
  intro u0 σ
  refine ⟨prop2_localization M m1 ρ hρ0 hρ1 hSR, ?_, ?_⟩
  · -- Clause 2a
    intro c d hc hcd hd hσ0 hθ1
    have hno_gap : ∀ x y : ℝ, c ≤ x → x < y → y ≤ d →
        (∀ I ∈ m1.pools, ∀ t ∈ Ioo x y, ¬ (I.α < t ∧ t < I.β)) → False := by
      intro x y hcx hxy hyd hgap
      have h1m := (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hc.trans hcx) hxy (hyd.trans hd)
        hgap (fun t ht => hσ0 t ⟨hcx.trans ht.1, ht.2.trans hyd⟩)).2
      have h1m_oo : ∀ᵐ t ∂(volume.restrict (Ioo x y)), θ.θ 0 t = 1 / (M.m : ℝ) :=
        ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h1m
      have h1_oo : ∀ᵐ t ∂(volume.restrict (Ioo x y)), θ.θ 0 t = 1 :=
        ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hcx hyd) le_rfl) hθ1
      have hcomb : ∀ᵐ t ∂(volume.restrict (Ioo x y)), (1 : ℝ) = 1 / (M.m : ℝ) := by
        filter_upwards [h1_oo, h1m_oo] with t ht1 ht2; linarith
      have hpos_vol : volume (Ioo x y) ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne'
      have : (ae (volume.restrict (Ioo x y))).NeBot := by
        rw [ae_neBot]
        intro h; apply hpos_vol
        simpa [Measure.restrict_apply_univ] using congrArg (fun μ => μ Set.univ) h
      obtain ⟨_, ht⟩ := hcomb.exists
      have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
      have hlt : 1 / (M.m : ℝ) < 1 := (div_lt_one M.m_pos_real).mpr (by linarith)
      linarith
    have hcover_closed : Ioo c d ⊆ ⋃ I ∈ m1.pools, Icc I.α I.β := by
      intro v hv
      by_contra hnot
      let K : Set ℝ := ⋃ I ∈ m1.pools, Icc I.α I.β
      have hK_cl : IsClosed K := by
        have : K = ⋃ I ∈ m1.pools.toFinset, Icc I.α I.β := by ext t; simp [K]
        rw [this]; exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun _ _ => isClosed_Icc)
      have hopen : IsOpen (Ioo c d \ K) := isOpen_Ioo.sdiff hK_cl
      obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hopen v ⟨hv, hnot⟩
      have hsub : Icc (v - δ / 2) (v + δ / 2) ⊆ Ioo c d \ K := fun t ht => hδ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      exact hno_gap (v - δ / 2) (v + δ / 2) (hsub (left_mem_Icc.mpr (by linarith))).1.1.le (by linarith)
        (hsub (right_mem_Icc.mpr (by linarith))).1.2.le
        (fun I hI t ht htI => (hsub (Ioo_subset_Icc_self ht)).2
          (Set.mem_iUnion₂.mpr ⟨I, hI, Ioo_subset_Icc_self htI⟩))
    have hno_end_in : ∀ I ∈ m1.pools, I.α ∉ Ioo c d ∧ I.β ∉ Ioo c d := by
      have hno_touch : ∀ I ∈ m1.pools, ∀ J ∈ m1.pools, I.β = J.α → I.β ∉ Ioo c d := by
        intro I hI J hJ htouch he
        have hI_in := m1.hpools_in I hI
        have hJ_in := m1.hpools_in J hJ
        let x₁ := max c I.α
        let y₂ := min d J.β
        have hx1_lt : x₁ < I.β := max_lt he.1 I.hαβ
        have hy2_gt : J.α < y₂ := lt_min (htouch ▸ he.2) J.hαβ
        have hI_res := (prop2_sigma_zero_in_pool M m1 ρ hρ0 hρ1 hSR hI (hc.trans (le_max_left _ _))
          (le_max_right _ _) hx1_lt le_rfl (fun t ht => hσ0 t ⟨(le_max_left _ _).trans ht.1, ht.2.trans he.2.le⟩)).1
        have hJ_res := (prop2_sigma_zero_in_pool M m1 ρ hρ0 hρ1 hSR hJ (hc.trans (htouch ▸ he.1.le))
          le_rfl hy2_gt (min_le_right _ _) (fun t ht => hσ0 t ⟨(htouch ▸ he.1.le).trans ht.1, ht.2.trans (min_le_left _ _)⟩)).1
        have hpow_eq : poolAvg M.n (effDist M θ 0 I.α) (effDist M θ 0 I.β) =
            poolAvg M.n (effDist M θ 0 J.α) (effDist M θ 0 J.β) := by
          have h1 := hI_res I.β (right_mem_Icc.mpr hx1_lt.le)
          have h2 := hJ_res J.α (left_mem_Icc.mpr hy2_gt.le)
          rw [htouch] at h1 ⊢; linarith
        have hF1_inc_I : effDist M θ 0 x₁ < effDist M θ 0 I.β := by
          have hsub := effDist_sub θ 0 (hx1_lt.le.trans hI_in.2) hI_in.2
          have hθ1_sub : ∀ᵐ t ∂(volume.restrict (Ioo x₁ I.β)), θ.θ 0 t = 1 :=
            ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (le_max_left _ _) he.2.le) le_rfl) hθ1
          have hae := (ae_restrict_iff' measurableSet_Ioo).mp hθ1_sub
          have hint_eq : ∫ t in x₁..I.β, θ.θ 0 t * M.f t = M.F I.β - M.F x₁ := by
            rw [← M.integral_f (hx1_lt.le.trans hI_in.2) hI_in.2]
            rw [intervalIntegral.integral_of_le hx1_lt.le, intervalIntegral.integral_of_le hx1_lt.le,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine integral_congr_ae ?_
            change ∀ᵐ t ∂(volume.restrict (Ioo x₁ I.β)), θ.θ 0 t * M.f t = M.f t
            rw [ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [hae] with t ht hmem; rw [ht hmem, one_mul]
          have hFlt := M.F_strictMonoOn ⟨(le_max_right _ _).trans (hc.trans (le_max_left _ _)), hx1_lt.le.trans hI_in.2⟩
            ⟨(le_max_right _ _).trans (hc.trans he.1.le), hI_in.2⟩ hx1_lt
          linarith
        have hF1_inc_J : effDist M θ 0 J.α < effDist M θ 0 y₂ := by
          have hy2_le1 : y₂ ≤ 1 := (min_le_right d J.β).trans hJ_in.2
          have hsub := effDist_sub θ 0 (hy2_gt.le.trans hy2_le1) hy2_le1
          have hθ1_sub : ∀ᵐ t ∂(volume.restrict (Ioo J.α y₂)), θ.θ 0 t = 1 :=
            ae_mono (Measure.restrict_mono (Ioo_subset_Ioo (htouch ▸ he.1.le) (min_le_left _ _)) le_rfl) hθ1
          have hae := (ae_restrict_iff' measurableSet_Ioo).mp hθ1_sub
          have hint_eq : ∫ t in J.α..y₂, θ.θ 0 t * M.f t = M.F y₂ - M.F J.α := by
            rw [← M.integral_f (hy2_gt.le.trans ((min_le_right _ _).trans hJ_in.2)) ((min_le_right _ _).trans hJ_in.2)]
            rw [intervalIntegral.integral_of_le hy2_gt.le, intervalIntegral.integral_of_le hy2_gt.le,
              integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
            refine integral_congr_ae ?_
            change ∀ᵐ t ∂(volume.restrict (Ioo J.α y₂)), θ.θ 0 t * M.f t = M.f t
            rw [ae_restrict_iff' measurableSet_Ioo]
            filter_upwards [hae] with t ht hmem; rw [ht hmem, one_mul]
          have hFlt := M.F_strictMonoOn ⟨(le_max_right _ _).trans (hc.trans (htouch ▸ he.1.le)), hy2_gt.le.trans ((min_le_right _ _).trans hJ_in.2)⟩
            ⟨(le_max_right _ _).trans (hc.trans ((htouch ▸ he.1.le).trans hy2_gt.le)), (min_le_right _ _).trans hJ_in.2⟩ hy2_gt
          linarith
        have hF1_Iα_lt : effDist M θ 0 I.α < effDist M θ 0 I.β :=
          (vs_effDist_monotoneOn θ 0 (I.hαβ.le.trans hI_in.2) (hx1_lt.le.trans hI_in.2) (le_max_right _ _)).trans_lt hF1_inc_I
        have hF1_Jα_lt : effDist M θ 0 J.α < effDist M θ 0 J.β :=
          hF1_inc_J.trans_le (vs_effDist_monotoneOn θ 0 ((min_le_right _ _).trans hJ_in.2) hJ_in.2 (min_le_right _ _))
        have h1 := (vs_poolAvg_strict_bounds M.hn (effDist_nonneg θ 0 (I.hαβ.le.trans hI_in.2)) hF1_Iα_lt).2
        have h2 := (vs_poolAvg_strict_bounds M.hn (effDist_nonneg θ 0 (J.hαβ.le.trans hJ_in.2)) hF1_Jα_lt).1
        rw [htouch] at h1 hpow_eq
        linarith
      intro I hI
      constructor
      · intro hα
        by_cases htouch : ∃ J ∈ m1.pools, J.β = I.α
        · obtain ⟨J, hJ, hJeq⟩ := htouch
          exact hno_touch J hJ I hI hJeq (hJeq ▸ hα)
        · push Not at htouch
          let leftPools := m1.pools.filter (fun J => decide (J.β < I.α))
          let lo : ℝ := leftPools.foldr (fun J acc => max J.β acc) c
          have hlo_lt : lo < I.α := by
            have haux : ∀ L : List Pool, (∀ J ∈ L, J.β < I.α) → L.foldr (fun J acc => max J.β acc) c < I.α := by
              intro L; induction L with
              | nil => intro _; exact hα.1
              | cons J L ih =>
                intro hL
                exact max_lt (hL J List.mem_cons_self) (ih fun K hK => hL K (List.mem_cons_of_mem J hK))
            exact haux leftPools (fun J hJ => by simp [leftPools] at hJ; exact hJ.2)
          have hlo_ge_c : c ≤ lo := by
            have haux : ∀ L : List Pool, c ≤ L.foldr (fun J acc => max J.β acc) c := by
              intro L; induction L with
              | nil => exact le_rfl
              | cons J L ih => exact ih.trans (le_max_right _ _)
            exact haux leftPools
          have hlo_ge_J : ∀ J ∈ leftPools, J.β ≤ lo := by
            have haux : ∀ L : List Pool, ∀ J ∈ L, J.β ≤ L.foldr (fun K acc => max K.β acc) c := by
              intro L; induction L with
              | nil => intro _ h; simp at h
              | cons K L ih =>
                intro J hJ; rcases List.mem_cons.mp hJ with rfl | hJL
                · exact le_max_left _ _
                · exact (ih J hJL).trans (le_max_right _ _)
            exact haux leftPools
          exact hno_gap lo I.α hlo_ge_c hlo_lt hα.2.le (fun J hJ t ht htJ => by
            by_cases hJI : J = I
            · subst hJI; linarith [ht.2, htJ.1]
            · rcases pgc_list_pairwise_symm (fun _ _ h => Or.symm h) m1.hpools_disj J hJ I hI hJI with hle | hge
              · have hlt : J.β < I.α := lt_of_le_of_ne hle (htouch J hJ)
                have hJmem : J ∈ leftPools := by simp [leftPools, hJ, hlt]
                linarith [hlo_ge_J J hJmem, ht.1, htJ.2]
              · linarith [I.hαβ, ht.2, htJ.1])
      · intro hβ
        by_cases htouch : ∃ J ∈ m1.pools, I.β = J.α
        · obtain ⟨J, hJ, hJeq⟩ := htouch
          exact hno_touch I hI J hJ hJeq hβ
        · push Not at htouch
          let rightPools := m1.pools.filter (fun J => decide (I.β < J.α))
          let hi : ℝ := rightPools.foldr (fun J acc => min J.α acc) d
          have hhi_gt : I.β < hi := by
            have haux : ∀ L : List Pool, (∀ J ∈ L, I.β < J.α) → I.β < L.foldr (fun J acc => min J.α acc) d := by
              intro L; induction L with
              | nil => intro _; exact hβ.2
              | cons J L ih =>
                intro hL
                exact lt_min (hL J List.mem_cons_self) (ih fun K hK => hL K (List.mem_cons_of_mem J hK))
            exact haux rightPools (fun J hJ => by simp [rightPools] at hJ; exact hJ.2)
          have hhi_le_d : hi ≤ d := by
            have haux : ∀ L : List Pool, L.foldr (fun J acc => min J.α acc) d ≤ d := by
              intro L; induction L with
              | nil => exact le_rfl
              | cons J L ih => exact (min_le_right _ _).trans ih
            exact haux rightPools
          have hhi_le_J : ∀ J ∈ rightPools, hi ≤ J.α := by
            have haux : ∀ L : List Pool, ∀ J ∈ L, L.foldr (fun K acc => min K.α acc) d ≤ J.α := by
              intro L; induction L with
              | nil => intro _ h; simp at h
              | cons K L ih =>
                intro J hJ; rcases List.mem_cons.mp hJ with rfl | hJL
                · exact min_le_left _ _
                · exact (min_le_right _ _).trans (ih J hJL)
            exact haux rightPools
          exact hno_gap I.β hi hβ.1.le hhi_gt hhi_le_d (fun J hJ t ht htJ => by
            by_cases hJI : J = I
            · subst hJI; linarith [ht.1, htJ.2]
            · rcases pgc_list_pairwise_symm (fun _ _ h => Or.symm h) m1.hpools_disj I hI J hJ (Ne.symm hJI) with hle | hge
              · have hlt : I.β < J.α := lt_of_le_of_ne hle (htouch J hJ)
                have hJmem : J ∈ rightPools := by simp [rightPools, hJ, hlt]
                linarith [hhi_le_J J hJmem, ht.2, htJ.1]
              · linarith [I.hαβ, ht.1, htJ.2])
    let mid := (c + d) / 2
    have hmid : mid ∈ Ioo c d := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hmid_in := hcover_closed hmid
    simp only [mem_iUnion] at hmid_in
    obtain ⟨I, hI, hI_mid⟩ := hmid_in
    have hnoI := hno_end_in I hI
    have hα_le : I.α ≤ c := by
      by_contra hlt; push Not at hlt
      exact hnoI.1 ⟨hlt, hI_mid.1.trans_lt hmid.2⟩
    have hd_le : d ≤ I.β := by
      by_contra hlt; push Not at hlt
      exact hnoI.2 ⟨hmid.1.trans_le hI_mid.2, hlt⟩
    exact ⟨I, hI, hα_le, hd_le⟩
  · -- Clause 2b: convexity of `{σ = 0}` inside a single pool `I`
    intro I hI c₁ d₁ c₂ d₂ hc1 hcd1 hd1 hα1 hβ1 hσ1 hc2 hcd2 hd2 hα2 hβ2 hσ2
    have hinit := (prop2_sigma_pos_initial M m1 ρ hρ0 hρ1 hSR).2
    obtain ⟨v_hat, _, hpos_oo, hle_above, hle_at_vhat, _, _⟩ := hinit
    have hbot_le_u0 : max (min m1.r ρ) M.a ≤ u0 :=
      max_le_max_right M.a ((min_le_left _ _).trans (le_max_left _ _))
    have hc_ge_vh : ∀ c d : ℝ, u0 ≤ c → c < d → (∀ v ∈ Icc c d, σ v = 0) → v_hat ≤ c := by
      intro c d huc hcd hσcd
      by_contra hlt; push Not at hlt
      let t := (c + min d v_hat) / 2
      have ht_gt : c < t := by dsimp [t]; linarith [lt_min hcd hlt]
      have ht_lt_d : t < d := by dsimp [t]; linarith [min_le_left d v_hat, lt_min hcd hlt]
      have ht_lt_vh : t < v_hat := by dsimp [t]; linarith [min_le_right d v_hat, lt_min hcd hlt]
      have hpos_t : 0 < σ t := hpos_oo t ⟨(hbot_le_u0.trans huc).trans_lt ht_gt, ht_lt_vh⟩
      have h0_t : σ t = 0 := hσcd t ⟨ht_gt.le, ht_lt_d.le⟩
      linarith
    have hvh_le_lo : v_hat ≤ min c₁ c₂ := le_min (hc_ge_vh c₁ d₁ hc1 hcd1 hσ1) (hc_ge_vh c₂ d₂ hc2 hcd2 hσ2)
    have hlo_lt_hi : min c₁ c₂ < max d₁ d₂ := lt_of_le_of_lt (min_le_left _ _) (hcd1.trans_le (le_max_left _ _))
    have hhi_le1 : max d₁ d₂ ≤ 1 := max_le hd1 hd2
    have hvh_lt1 : v_hat < 1 := lt_of_le_of_lt hvh_le_lo (hlo_lt_hi.trans_le hhi_le1)
    have hnp : ∀ v ∈ Icc (min c₁ c₂) (max d₁ d₂), σ v ≤ 0 := by
      intro v hv
      rcases eq_or_lt_of_le (hvh_le_lo.trans hv.1) with rfl | hgt
      · exact hle_at_vhat hvh_lt1
      · exact hle_above v ⟨hgt, hv.2.trans hhi_le1⟩
    have hσ_lo : σ (min c₁ c₂) = 0 := by
      rcases min_cases c₁ c₂ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact hσ1 c₁ (left_mem_Icc.mpr hcd1.le)
      · rw [h]; exact hσ2 c₂ (left_mem_Icc.mpr hcd2.le)
    have hσ_hi : σ (max d₁ d₂) = 0 := by
      rcases max_cases d₁ d₂ with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h]; exact hσ1 d₁ (right_mem_Icc.mpr hcd1.le)
      · rw [h]; exact hσ2 d₂ (right_mem_Icc.mpr hcd2.le)
    have hσ_all : ∀ v ∈ Icc (min c₁ c₂) (max d₁ d₂), σ v = 0 := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with rfl | h1
      · exact hσ_lo
      · rcases eq_or_lt_of_le hv.2 with rfl | h2
        · exact hσ_hi
        · exact prop2_pool_zero_set_convex M m1 ρ hρ0 hρ1 hSR hI (le_min hc1 hc2) (le_min hα1 hα2)
            h1 h2 (max_le hβ1 hβ2) hnp hσ_lo hσ_hi
    exact ⟨hσ_all, (prop2_sigma_zero_in_pool M m1 ρ hρ0 hρ1 hSR hI (le_min hc1 hc2)
      (le_min hα1 hα2) hlo_lt_hi (max_le hβ1 hβ2) hσ_all).2⟩

/-- Elementary Bernoulli lower bound `1 - k * x ≤ (1 - x) ^ k` for `x ∈ [0, 1]`. -/
private lemma pgc_one_sub_mul_le_pow : ∀ (k : ℕ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have h1 := ih hx
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    calc 1 - ((k + 1 : ℕ) : ℝ) * x
        ≤ (1 - x) * (1 - (k : ℝ) * x) := by
          have heq : (1 - x) * (1 - (k : ℝ) * x) = 1 - ((k + 1 : ℕ) : ℝ) * x + (k : ℝ) * x ^ 2 := by
            push_cast; ring
          have hnn : (0 : ℝ) ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
          linarith
      _ ≤ (1 - x) * (1 - x) ^ k := mul_le_mul_of_nonneg_left h1 h1x
      _ = (1 - x) ^ (k + 1) := by rw [pow_succ']

/-- Elementary upper bound `(1 + x) ^ k ≤ 1 + k * 2^k * x` for `x ∈ [0, 1]`. -/
private lemma pgc_one_add_pow_le : ∀ (k : ℕ) {x : ℝ}, x ∈ Icc (0 : ℝ) 1 →
    (1 + x) ^ k ≤ 1 + (k : ℝ) * (2 : ℝ) ^ k * x := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have h1 := ih hx
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (1 + x) ^ (k + 1) = (1 + x) * (1 + x) ^ k := by rw [pow_succ']
      _ ≤ (1 + x) * (1 + (k : ℝ) * (2 : ℝ) ^ k * x) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hx.1])
      _ = 1 + (1 + (k : ℝ) * (2 : ℝ) ^ k + (k : ℝ) * (2 : ℝ) ^ k * x) * x := by ring
      _ ≤ 1 + ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) * x := by
          have hcoef : 1 + (k : ℝ) * (2 : ℝ) ^ k + (k : ℝ) * (2 : ℝ) ^ k * x ≤
              ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by
            push_cast
            rw [pow_succ']
            have hkx : (k : ℝ) * (2 : ℝ) ^ k * x ≤ (k : ℝ) * (2 : ℝ) ^ k := by
              nlinarith [hx.2, mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ (2 : ℝ) ^ k)]
            nlinarith [h2k, hk0, hkx]
          nlinarith [hx.1, hcoef]

/-- **Lemma A.3(i) (`qStar = q_lo + d / 2 + O(d²)`)**:
For every `n ≥ 2` and `0 ≤ q_lo < q_hi < 1` with `d := q_hi - q_lo ≤ (1 - q_lo) / 2`,
`|(qStar n q_lo q_hi - q_lo) - d / 2| ≤ C * d²` with explicit constant
`C = (n - 2) * 2^(n - 2) / (1 - q_lo)` (and hence for `bandQStar M v₁ v₄`,
`G₄ - G₃ = ((m - 1)/(2m)) Δ + O(Δ²)`). -/
theorem lemmaA3_qStar_asymp {n : ℕ} (hn : 2 ≤ n) {q_lo q_hi : ℝ}
    (hq_lt : q_lo < q_hi) (hq_hi1 : q_hi < 1) (hd_half : q_hi - q_lo ≤ (1 - q_lo) / 2) :
    let d := q_hi - q_lo
    let C := ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) / (1 - q_lo)
    |(qStar n q_lo q_hi - q_lo) - d / 2| ≤ C * d ^ 2 := by
  intro d C
  have hd_pos : 0 < d := sub_pos.mpr hq_lt
  have hA4 : 0 < 1 - q_lo := by linarith
  have hA1 : (1 - q_lo) / 2 ≤ 1 - q_hi := by linarith
  have hA1_pos : 0 < 1 - q_hi := by linarith
  have hsand := qStar_ratio_sandwich hn hq_lt hq_hi1
  have hlo_ratio : 1 - ((n - 2 : ℕ) : ℝ) * (d / (1 - q_lo)) ≤ ((1 - q_hi) / (1 - q_lo)) ^ (n - 2) := by
    have heq : (1 - q_hi) / (1 - q_lo) = 1 - d / (1 - q_lo) := by
      dsimp only [d]; field_simp [hA4.ne']; ring
    rw [heq]
    exact pgc_one_sub_mul_le_pow (n - 2) ⟨div_nonneg hd_pos.le hA4.le,
      (div_le_one hA4).mpr (by linarith)⟩
  have hhi_ratio : ((1 - q_lo) / (1 - q_hi)) ^ (n - 2) ≤
      1 + ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) * (2 * d / (1 - q_lo)) := by
    have heq : (1 - q_lo) / (1 - q_hi) = 1 + d / (1 - q_hi) := by
      dsimp only [d]; field_simp [hA1_pos.ne']; ring
    rw [heq]
    have hx_le : d / (1 - q_hi) ≤ 2 * d / (1 - q_lo) := by
      rw [div_le_div_iff₀ hA1_pos hA4]; nlinarith
    have hx_le1 : d / (1 - q_hi) ≤ 1 :=
      hx_le.trans ((div_le_one hA4).mpr (by linarith))
    have h1 := pgc_one_add_pow_le (n - 2) ⟨div_nonneg hd_pos.le hA1_pos.le, hx_le1⟩
    have hc_nn : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) := by positivity
    nlinarith
  have hlo_y : d / 2 - C * d ^ 2 ≤ qStar n q_lo q_hi - q_lo := by
    have h1 : (1 / 2 : ℝ) * (1 - ((n - 2 : ℕ) : ℝ) * (d / (1 - q_lo))) * d ≤
        qStar n q_lo q_hi - q_lo := by
      have hm := (le_div_iff₀ hd_pos).mp hsand.1
      nlinarith
    have h2 : ((n - 2 : ℕ) : ℝ) / (2 * (1 - q_lo)) ≤ C := by
      dsimp only [C]
      have h2p : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := one_le_pow₀ (by norm_num)
      rw [div_le_div_iff₀ (by positivity) hA4]
      have hnn : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) * (1 - q_lo) := mul_nonneg (Nat.cast_nonneg _) hA4.le
      nlinarith [mul_le_mul_of_nonneg_right h2p hnn]
    have heq1 : (1 / 2 : ℝ) * (1 - ((n - 2 : ℕ) : ℝ) * (d / (1 - q_lo))) * d =
        d / 2 - (((n - 2 : ℕ) : ℝ) / (2 * (1 - q_lo))) * d ^ 2 := by
      field_simp [hA4.ne']
    rw [heq1] at h1
    nlinarith [sq_nonneg d]
  have hhi_y : qStar n q_lo q_hi - q_lo ≤ d / 2 + C * d ^ 2 := by
    have h1 : qStar n q_lo q_hi - q_lo ≤
        (1 / 2 : ℝ) * (1 + ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) * (2 * d / (1 - q_lo))) * d := by
      have hm := (div_le_iff₀ hd_pos).mp hsand.2
      nlinarith
    have heq2 : (1 / 2 : ℝ) * (1 + ((n - 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) * (2 * d / (1 - q_lo))) * d =
        d / 2 + C * d ^ 2 := by
      dsimp only [C]; field_simp [hA4.ne']
    rwa [heq2] at h1
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Helper: integration by parts for `g(x)^(n - 1)` where `g(x) = c₀ + (F(x) - F(c)) / (m - 1)`
on `[c, d] ⊆ [a, 1]` (public analog of `VisitStage.outer_endpoint_strict_bounds`). -/
private lemma pgc_outer_endpoint_bounds {c d : ℝ} (hc : M.a ≤ c) (hcd : c < d) (hd : d ≤ 1)
    {c₀ c₁ : ℝ} (hc0 : 0 ≤ c₀) (hc1 : c₁ = c₀ + (M.F d - M.F c) / ((M.m : ℝ) - 1)) :
    let g : ℝ → ℝ := fun v => c₀ + (M.F v - M.F c) / ((M.m : ℝ) - 1)
    let xStar : ℝ := (d * c₁ ^ (M.n - 1) - c * c₀ ^ (M.n - 1) - ∫ v in c..d, (g v) ^ (M.n - 1)) /
      (c₁ ^ (M.n - 1) - c₀ ^ (M.n - 1))
    0 < c₁ ^ (M.n - 1) - c₀ ^ (M.n - 1) ∧ c < xStar ∧ xStar < d := by
  intro g xStar
  have hsubIcc : Icc c d ⊆ Icc M.a 1 := Icc_subset_Icc hc hd
  have hg_cont : ContinuousOn g (Icc c d) :=
    continuousOn_const.add (((M.F_continuousOn.mono hsubIcc).sub continuousOn_const).div_const _)
  have hg_c : g c = c₀ := by dsimp only [g]; simp
  have hg_d : g d = c₁ := hc1.symm
  have hg_strict : StrictMonoOn g (Icc c d) := fun x hx y hy hxy => by
    dsimp only [g]
    have hFlt := M.F_strictMonoOn (hsubIcc hx) (hsubIcc hy) hxy
    linarith [div_lt_div_of_pos_right (sub_lt_sub_right hFlt (M.F c)) M.m_sub_one_pos_real]
  have hc0_lt_c1 : c₀ < c₁ := by
    have := hg_strict (left_mem_Icc.mpr hcd.le) (right_mem_Icc.mpr hcd.le) hcd
    rwa [hg_c, hg_d] at this
  have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
  have hden_pos : 0 < c₁ ^ (M.n - 1) - c₀ ^ (M.n - 1) :=
    sub_pos.mpr (pow_lt_pow_left₀ hc0_lt_c1 hc0 hn1)
  have h1 : 0 < ∫ v in c..d, (c₁ ^ (M.n - 1) - (g v) ^ (M.n - 1)) := by
    apply intervalIntegral.integral_pos hcd (continuousOn_const.sub (hg_cont.pow (M.n - 1)))
    · intro v hv
      have hle := hg_strict.monotoneOn ⟨hv.1.le, hv.2⟩ (right_mem_Icc.mpr hcd.le) hv.2
      rw [hg_d] at hle
      have hnn : 0 ≤ g v := by
        have := hg_strict.monotoneOn (left_mem_Icc.mpr hcd.le) ⟨hv.1.le, hv.2⟩ hv.1.le
        rw [hg_c] at this; exact hc0.trans this
      dsimp only [Pi.sub_apply, Pi.pow_apply]
      linarith [pow_le_pow_left₀ hnn hle (M.n - 1)]
    · exact ⟨c, left_mem_Icc.mpr hcd.le, by dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [hg_c]; linarith⟩
  have h2 : 0 < ∫ v in c..d, ((g v) ^ (M.n - 1) - c₀ ^ (M.n - 1)) := by
    apply intervalIntegral.integral_pos hcd ((hg_cont.pow (M.n - 1)).sub continuousOn_const)
    · intro v hv
      have hle := hg_strict.monotoneOn (left_mem_Icc.mpr hcd.le) ⟨hv.1.le, hv.2⟩ hv.1.le
      rw [hg_c] at hle
      dsimp only [Pi.sub_apply, Pi.pow_apply]
      linarith [pow_le_pow_left₀ hc0 hle (M.n - 1)]
    · exact ⟨d, right_mem_Icc.mpr hcd.le, by dsimp only [Pi.sub_apply, Pi.pow_apply]; rw [hg_d]; linarith⟩
  have hint_g : IntervalIntegrable (fun v => (g v) ^ (M.n - 1)) volume c d :=
    (hg_cont.pow (M.n - 1)).intervalIntegrable_of_Icc hcd.le
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint_g,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  have hx_mul : xStar * (c₁ ^ (M.n - 1) - c₀ ^ (M.n - 1)) =
      d * c₁ ^ (M.n - 1) - c * c₀ ^ (M.n - 1) - ∫ v in c..d, (g v) ^ (M.n - 1) :=
    div_mul_cancel₀ _ hden_pos.ne'
  exact ⟨hden_pos, by nlinarith, by nlinarith⟩

/-- **Lemma A.3(iii) Converse (Top-Reaching Band Construction)**:
For any `max ρ M.a < v₁ < 1`, let `(α, β₀) := bandToPool M (v₁, 1)`. Then `v₁ < α < β₀ < 1`,
and for EVERY `β ∈ [β₀, 1]`, the top-reaching band `[v₁, 1]` induces an explicit `IsSR`
continuation `θ` for `singlePoolMech ρ α β` satisfying `IsTopReachingBand M ρ α β θ v₁`. -/
theorem lemmaA3_top_reaching_converse {ρ v₁ : ℝ} (hρ0 : 0 ≤ ρ)
    (hu0_lt : max ρ M.a < v₁) (hv1_lt1 : v₁ < 1) :
    let α := (bandToPool M (v₁, 1)).1
    let β₀ := (bandToPool M (v₁, 1)).2
    v₁ < α ∧ α < β₀ ∧ β₀ < 1 ∧
    ∀ β ∈ Icc β₀ 1,
      ∃ (hρα : ρ ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (θ : VisitStrategy M),
        IsSR M (unilateralProfile M (singlePoolMech ρ α β hρ0 hρα hαβ hβ1) ρ hρ0
          (hρα.trans (hαβ.le.trans hβ1))) θ ∧
        IsTopReachingBand M ρ α β θ v₁ := by
  have ha_lt_v1 : M.a < v₁ := (le_max_right ρ M.a).trans_lt hu0_lt
  have hρ_lt_v1 : ρ < v₁ := (le_max_left ρ M.a).trans_lt hu0_lt
  have hcond : M.a ≤ v₁ ∧ v₁ < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := ⟨ha_lt_v1.le, hv1_lt1, le_rfl⟩
  let hex := band_coords_exist M hcond.1 hcond.2.1 hcond.2.2
  let v₂ := hex.choose
  let v₃ := hex.choose_spec.choose
  obtain ⟨hv12, hv23, hv34, hFv2, hFv3⟩ := hex.choose_spec.choose_spec
  let qStar := bandQStar M v₁ 1
  have hqStar_pow := bandQStar_pow M ha_lt_v1.le hv1_lt1 le_rfl
  have hqStar_bds := bandQStar_bounds M ha_lt_v1.le hv1_lt1 le_rfl
  let g1 : ℝ → ℝ := fun v => M.A v₁ + (M.F v - M.F v₁) / ((M.m : ℝ) - 1)
  let g2 : ℝ → ℝ := fun v => 1 - qStar + (M.F v - M.F v₃) / ((M.m : ℝ) - 1)
  have hg1_v1 : g1 v₁ = M.A v₁ := by dsimp only [g1]; simp
  have hg1_v2 : g1 v₂ = 1 - qStar := by
    dsimp only [g1]; rw [hFv2]; unfold Market.A
    have hm1 := M.m_sub_one_pos_real.ne'; field_simp [hm1]; ring
  have hg2_v3 : g2 v₃ = 1 - qStar := by dsimp only [g2]; simp
  have hg2_1 : g2 1 = 1 := by
    dsimp only [g2]; rw [hFv3, M.hF_1, sub_self, zero_div, sub_zero]
    have hm1 := M.m_sub_one_pos_real.ne'; field_simp [hm1]; ring
  let α := (v₂ * (1 - qStar) ^ (M.n - 1) - v₁ * (M.A v₁) ^ (M.n - 1) -
      ∫ v in v₁..v₂, (g1 v) ^ (M.n - 1)) / ((1 - qStar) ^ (M.n - 1) - (M.A v₁) ^ (M.n - 1))
  let β₀ := (1 * (M.A 1) ^ (M.n - 1) - v₃ * (1 - qStar) ^ (M.n - 1) -
      ∫ v in v₃..1, (g2 v) ^ (M.n - 1)) / ((M.A 1) ^ (M.n - 1) - (1 - qStar) ^ (M.n - 1))
  have hbtp : bandToPool M (v₁, 1) = (α, β₀) := by unfold bandToPool; simp only [hcond]; rfl
  dsimp only; rw [hbtp]; dsimp only
  have hr_nn : 0 ≤ 1 - qStar := (M.A_mem_Icc hv1_lt1.le).1.trans hqStar_bds.1.le
  have hα_out := pgc_outer_endpoint_bounds M ha_lt_v1.le hv12 (hv23.trans hv34).le
    (M.A_mem_Icc hv1_lt1.le).1 hg1_v2.symm
  have hβ_out := pgc_outer_endpoint_bounds M (ha_lt_v1.le.trans (hv12.le.trans hv23.le)) hv34 le_rfl
    (c₁ := M.A 1) hr_nn (by rw [M.A_one]; exact hg2_1.symm)
  have hα_bds : v₁ < α ∧ α < v₂ := ⟨hα_out.2.1, hα_out.2.2⟩
  have hβ0_bds : v₃ < β₀ ∧ β₀ < 1 := ⟨hβ_out.2.1, hβ_out.2.2⟩
  refine ⟨hα_bds.1, hα_bds.2.trans (hv23.trans hβ0_bds.1), hβ0_bds.2, ?_⟩
  intro β hβ
  have hρα : ρ ≤ α := hρ_lt_v1.le.trans hα_bds.1.le
  have hαβ : α < β := (hα_bds.2.trans (hv23.trans hβ0_bds.1)).trans_le hβ.1
  have hβ1 : β ≤ 1 := hβ.2
  have hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1)
  let m1 := singlePoolMech ρ α β hρ0 hρα hαβ hβ1
  let I0 : Pool := ⟨α, β, hαβ⟩
  have hI0 : I0 ∈ m1.pools := by simp [m1, singlePoolMech, I0]
  let θ := bandVisit M v₁ v₂ v₃ 1
  have hmass_23 : M.F v₃ - M.F v₂ = (1 - M.F v₁) / (M.m : ℝ) := by
    rw [hFv2, hFv3, M.hF_1]; have hm := M.m_pos_real.ne'; field_simp [hm]; ring
  -- Effective distributions for `θ = bandVisit M v₁ v₂ v₃ 1`
  have hF1_34 : ∀ v ∈ Icc v₃ 1, effDist M θ 0 v = 1 := fun v hv => by
    unfold effDist
    have h0 : ∫ u in v..1, θ.θ 0 u * M.f u = 0 := by
      have hcongr : ∫ u in v..1, θ.θ 0 u * M.f u = ∫ _ in v..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ u ∂volume, u ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with u hu1 hu
        rw [uIoc_of_le hv.2] at hu
        have h14 : u ∈ Ioo v₁ 1 := ⟨(hv12.trans hv23).trans_le (hv.1.trans hu.1.le), lt_of_le_of_ne hu.2 hu1⟩
        have hnot23 : u ∉ Ioo v₂ v₃ := fun h => not_lt.mpr (hv.1.trans hu.1.le) h.2
        dsimp only [θ, bandVisit]; simp only [ite_true, hnot23, h14, ite_false, zero_mul]
      rw [hcongr]; simp
    linarith
  have hF1_23 : ∀ v ∈ Icc v₂ v₃, effDist M θ 0 v = M.A v₁ + (M.F v - M.F v₂) := fun v hv => by
    have hsub := effDist_sub θ 0 (hv.2.trans hv34.le) hv34.le
    have h1 : ∫ u in v..v₃, θ.θ 0 u * M.f u = M.F v₃ - M.F v := by
      have hcongr : ∫ u in v..v₃, θ.θ 0 u * M.f u = ∫ u in v..v₃, M.f u := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ u ∂volume, u ≠ v₃ := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with u huv3 hu
        rw [uIoc_of_le hv.2] at hu
        have h23 : u ∈ Ioo v₂ v₃ := ⟨hv.1.trans_lt hu.1, lt_of_le_of_ne hu.2 huv3⟩
        dsimp only [θ, bandVisit]; simp only [ite_true, h23, one_mul]
      rw [hcongr, M.integral_f (hv.2.trans hv34.le) hv34.le]
    rw [hF1_34 v₃ (left_mem_Icc.mpr hv34.le)] at hsub
    have hAdiff : 1 - M.A v₁ = (1 - M.F v₁) / (M.m : ℝ) := by unfold Market.A; ring
    linarith
  have hF1_12 : ∀ v ∈ Icc v₁ v₂, effDist M θ 0 v = M.A v₁ := fun v hv => by
    have hsub := effDist_sub θ 0 (hv.2.trans (hv23.trans hv34).le) (hv23.trans hv34).le
    have h0 : ∫ u in v..v₂, θ.θ 0 u * M.f u = 0 := by
      have hcongr : ∫ u in v..v₂, θ.θ 0 u * M.f u = ∫ _ in v..v₂, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ u ∂volume, u ≠ v₂ := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with u huv2 hu
        rw [uIoc_of_le hv.2] at hu
        have h14 : u ∈ Ioo v₁ 1 := ⟨hv.1.trans_lt hu.1, hu.2.trans_lt (hv23.trans hv34)⟩
        have hnot23 : u ∉ Ioo v₂ v₃ := fun h => not_lt.mpr hu.2 h.1
        dsimp only [θ, bandVisit]; simp only [ite_true, hnot23, h14, ite_false, zero_mul]
      rw [hcongr]; simp
    rw [hF1_23 v₂ (left_mem_Icc.mpr hv23.le), sub_self, add_zero] at hsub; linarith
  have hF1_01 : ∀ v ≤ v₁, effDist M θ 0 v = M.A v := fun v hv => by
    have hsub := effDist_sub θ 0 (hv.trans hv1_lt1.le) hv1_lt1.le
    have h1 : ∫ u in v..v₁, θ.θ 0 u * M.f u = (M.F v₁ - M.F v) / (M.m : ℝ) := by
      have hcongr : ∫ u in v..v₁, θ.θ 0 u * M.f u = ∫ u in v..v₁, (1 / (M.m : ℝ)) * M.f u := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with u hu
        rw [uIoc_of_le hv] at hu
        have hnot14 : u ∉ Ioo v₁ 1 := fun h => not_lt.mpr hu.2 h.1
        have hnot23 : u ∉ Ioo v₂ v₃ := fun h => not_lt.mpr (hu.2.trans hv12.le) h.1
        dsimp only [θ, bandVisit]; simp only [ite_true, hnot23, hnot14, ite_false]
      rw [hcongr, intervalIntegral.integral_const_mul, M.integral_f (hv.trans hv1_lt1.le) hv1_lt1.le]; ring
    rw [hF1_12 v₁ (left_mem_Icc.mpr hv12.le), h1] at hsub; unfold Market.A at hsub ⊢
    have hsum : (1 - M.F v₁) / (M.m : ℝ) + (M.F v₁ - M.F v) / (M.m : ℝ) = (1 - M.F v) / (M.m : ℝ) := by ring
    linarith
  have hFriv_sym : ∀ j : Fin M.m, j ≠ 0 → ∀ v ≤ 1, effDist M θ j v = FrivOf M (effDist M θ 0) v := by
    intro j hj v hv
    have hsum := effDist_sum_one_sub θ hv
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))] at hsum
    have hall_eq : ∀ k : Fin M.m, k ≠ 0 → effDist M θ k v = effDist M θ j v := fun k hk => by
      unfold effDist; congr 1; apply intervalIntegral.integral_congr
      intro u _; dsimp only [θ, bandVisit]
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hk), ite_eq_right_iff.mpr (fun h => absurd h hj)]
    have hcongr : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M θ k v) =
        ((M.m : ℝ) - 1) * (1 - effDist M θ j v) := by
      rw [Finset.sum_congr rfl (fun k hk => by rw [hall_eq k (Finset.ne_of_mem_erase hk)]),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by have := M.hm; omega), Nat.cast_one]
    rw [hcongr] at hsum; unfold FrivOf
    have hm1 := M.m_sub_one_pos_real.ne'; field_simp [hm1]; linarith
  have hFriv_01 : ∀ v ≤ v₁, FrivOf M (effDist M θ 0) v = M.A v := fun v hv => by
    unfold FrivOf Market.A; rw [hF1_01 v hv]; unfold Market.A
    have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
  have hFriv_12 : ∀ v ∈ Icc v₁ v₂, FrivOf M (effDist M θ 0) v = g1 v := fun v hv => by
    unfold FrivOf; rw [hF1_12 v hv]; dsimp only [g1]; unfold Market.A
    have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
  have hFriv_23 : ∀ v ∈ Icc v₂ v₃, FrivOf M (effDist M θ 0) v = 1 - qStar := fun v hv => by
    unfold FrivOf; rw [hF1_23 v hv, hFv2]; unfold Market.A; dsimp only [qStar]
    have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
  have hFriv_34 : ∀ v ∈ Icc v₃ 1, FrivOf M (effDist M θ 0) v = g2 v := fun v hv => by
    unfold FrivOf; rw [hF1_34 v hv]; dsimp only [g2]; rw [hFv3, M.hF_1]
    have hm1 := M.m_sub_one_pos_real.ne'; field_simp [hm1]; ring
  have hF1_α : effDist M θ 0 α = M.A v₁ := hF1_12 α ⟨hα_bds.1.le, hα_bds.2.le⟩
  have hF1_β : effDist M θ 0 β = 1 := hF1_34 β ⟨hβ0_bds.1.le.trans hβ.1, hβ.2⟩
  -- Compute surplus gap `δ(v) = s₁(v) - s_riv(v)` and show `δ ≤ 0` everywhere, `δ = 0` on `[0, v₁] ∪ [v₂, v₃]`
  let δ : ℝ → ℝ := fun v =>
    surplus M m1 (effDist M θ 0) v - surplus M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) v
  have hδ_sub : ∀ x y : ℝ, x ≤ 1 → y ≤ 1 →
      δ y - δ x = ∫ t in x..y, (alloc M m1 (effDist M θ 0) t -
        alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) := fun x y hx hy => by
    dsimp only [δ]
    have h1 := surplus_sub M m1 (effDist M θ 0) (vs_effDist_monotoneOn θ 0)
      (fun u hu => effDist_nonneg θ 0 hu) hx hy
    have h2 := surplus_sub M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) (vs_effDist_monotoneOn θ _)
      (fun u hu => effDist_nonneg θ _ hu) hx hy
    have hi1 := alloc_intervalIntegrable M m1 (effDist M θ 0) (vs_effDist_monotoneOn θ 0)
      (fun u hu => effDist_nonneg θ 0 hu) hx hy
    have hi2 := alloc_intervalIntegrable M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) (vs_effDist_monotoneOn θ _)
      (fun u hu => effDist_nonneg θ _ hu) hx hy
    rw [intervalIntegral.integral_sub hi1 hi2]; linarith
  have hδ_0 : δ 0 = 0 := by simp [δ, surplus]
  have hδ_01 : ∀ v ∈ Icc (0 : ℝ) v₁, δ v = 0 := fun v hv => by
    have hsub := hδ_sub 0 v zero_le_one (hv.2.trans hv1_lt1.le)
    rw [hδ_0, sub_zero] at hsub
    have hc : ∫ t in (0 : ℝ)..v, (alloc M m1 (effDist M θ 0) t -
        alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) = ∫ _ in (0 : ℝ)..v, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht; rw [uIoc_of_le hv.1] at ht
      by_cases htρ : t < ρ
      · rw [alloc_below_r M m1 _ htρ, alloc_SPA, ite_eq_left_iff.mpr (fun h => absurd htρ h), sub_self]
      · push Not at htρ
        rw [alloc_off_pools M m1 _ htρ (fun I hI => by
          simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
          intro h; linarith [h.1, hα_bds.1, ht.2, hv.2]),
          alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr htρ)),
          hF1_01 t (ht.2.trans hv.2), hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans (hv.2.trans hv1_lt1.le)),
          hFriv_01 t (ht.2.trans hv.2), sub_self]
    rw [hsub, hc]; simp
  have hv1_0 : 0 ≤ v₁ := M.ha0.trans ha_lt_v1.le
  have hv2_1 : v₂ ≤ 1 := (hv23.trans hv34).le
  have hδ_v2 : δ v₂ = 0 := by
    have hsub := hδ_sub v₁ v₂ hv1_lt1.le hv2_1
    rw [hδ_01 v₁ ⟨hv1_0, le_rfl⟩, sub_zero] at hsub
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((alloc_intervalIntegrable M m1 (effDist M θ 0) (vs_effDist_monotoneOn θ 0) (fun u hu => effDist_nonneg θ 0 hu) hv1_lt1.le (hα_bds.2.le.trans hv2_1)).sub
       (alloc_intervalIntegrable M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) (vs_effDist_monotoneOn θ (rivalIdx M)) (fun u hu => effDist_nonneg θ (rivalIdx M) hu) hv1_lt1.le (hα_bds.2.le.trans hv2_1)))
      ((alloc_intervalIntegrable M m1 (effDist M θ 0) (vs_effDist_monotoneOn θ 0) (fun u hu => effDist_nonneg θ 0 hu) (hα_bds.2.le.trans hv2_1) hv2_1).sub
       (alloc_intervalIntegrable M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) (vs_effDist_monotoneOn θ (rivalIdx M)) (fun u hu => effDist_nonneg θ (rivalIdx M) hu) (hα_bds.2.le.trans hv2_1) hv2_1))
    have hc1 : ∫ t in v₁..α, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
        ∫ t in v₁..α, ((M.A v₁) ^ (M.n - 1) - (g1 t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ α := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t htα ht; rw [uIoc_of_le hα_bds.1.le] at ht
      rw [alloc_off_pools M m1 _ (hρ_lt_v1.le.trans ht.1.le) (fun I hI => by
        simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
        intro h; linarith [h.1, lt_of_le_of_ne ht.2 htα]),
        hF1_12 t ⟨ht.1.le, ht.2.trans hα_bds.2.le⟩,
        alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρ_lt_v1.le.trans ht.1.le))),
        hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans (hα_bds.2.le.trans hv2_1)),
        hFriv_12 t ⟨ht.1.le, ht.2.trans hα_bds.2.le⟩]
    have hc2 : ∫ t in α..v₂, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
        ∫ t in α..v₂, ((1 - qStar) ^ (M.n - 1) - (g1 t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht; rw [uIoc_of_le hα_bds.2.le] at ht
      rw [alloc_in_pool M m1 _ hI0 ⟨ht.1, ht.2.trans_lt (hv23.trans (hβ0_bds.1.trans_le hβ.1))⟩]
      dsimp only [I0]
      have hpa : poolAvg M.n (M.A v₁) 1 = (1 - qStar) ^ (M.n - 1) := by
        calc poolAvg M.n (M.A v₁) 1 = poolAvg M.n (M.A v₁) (M.A 1) := by rw [M.A_one]
          _ = (1 - qStar) ^ (M.n - 1) := hqStar_pow.1.symm
      rw [hF1_α, hF1_β, hpa,
        alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρα.trans ht.1.le))),
        hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans hv2_1),
        hFriv_12 t ⟨hα_bds.1.le.trans ht.1.le, ht.2⟩]
    have hg1_cont : ContinuousOn g1 (Icc v₁ v₂) :=
      continuousOn_const.add (((M.F_continuousOn.mono (Icc_subset_Icc ha_lt_v1.le hv2_1)).sub continuousOn_const).div_const _)
    have hg1_int1 : IntervalIntegrable (fun t => (g1 t) ^ (M.n - 1)) volume v₁ α :=
      ((hg1_cont.mono (Icc_subset_Icc_right hα_bds.2.le)).pow (M.n - 1)).intervalIntegrable_of_Icc hα_bds.1.le
    have hg1_int2 : IntervalIntegrable (fun t => (g1 t) ^ (M.n - 1)) volume α v₂ :=
      ((hg1_cont.mono (Icc_subset_Icc_left hα_bds.1.le)).pow (M.n - 1)).intervalIntegrable_of_Icc hα_bds.2.le
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg1_int1, intervalIntegral.integral_const, smul_eq_mul] at hc1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg1_int2, intervalIntegral.integral_const, smul_eq_mul] at hc2
    have hg1_add := intervalIntegral.integral_add_adjacent_intervals hg1_int1 hg1_int2
    have hα_mul : α * ((1 - qStar) ^ (M.n - 1) - (M.A v₁) ^ (M.n - 1)) =
        v₂ * (1 - qStar) ^ (M.n - 1) - v₁ * (M.A v₁) ^ (M.n - 1) - ∫ v in v₁..v₂, (g1 v) ^ (M.n - 1) :=
      div_mul_cancel₀ _ hα_out.1.ne'
    linarith
  have hδ_23 : ∀ v ∈ Icc v₂ v₃, δ v = 0 := fun v hv => by
    have hsub := hδ_sub v₂ v hv2_1 (hv.2.trans hv34.le)
    have hc : ∫ t in v₂..v, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
        ∫ _ in v₂..v, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht; rw [uIoc_of_le hv.1] at ht
      rw [alloc_in_pool M m1 _ hI0 ⟨hα_bds.2.trans ht.1, ht.2.trans_lt (hv.2.trans_lt (hβ0_bds.1.trans_le hβ.1))⟩]
      dsimp only [I0]
      have hpa : poolAvg M.n (M.A v₁) 1 = (1 - qStar) ^ (M.n - 1) := by
        calc poolAvg M.n (M.A v₁) 1 = poolAvg M.n (M.A v₁) (M.A 1) := by rw [M.A_one]
          _ = (1 - qStar) ^ (M.n - 1) := hqStar_pow.1.symm
      rw [hF1_α, hF1_β, hpa,
        alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ((hρ_lt_v1.le.trans hv12.le).trans ht.1.le))),
        hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans (hv.2.trans hv34.le)),
        hFriv_23 t ⟨ht.1.le, ht.2.trans hv.2⟩, sub_self]
    rw [hδ_v2, sub_zero, hc] at hsub; simpa using hsub
  -- At `v = 1`: `δ(1) = (1 - (1 - qStar)^(n-1)) * (β₀ - β) ≤ 0`!
  have hg2_cont : ContinuousOn g2 (Icc v₃ 1) :=
    continuousOn_const.add (((M.F_continuousOn.mono (Icc_subset_Icc (ha_lt_v1.le.trans (hv12.le.trans hv23.le)) le_rfl)).sub continuousOn_const).div_const _)
  have hδ_1_le : δ 1 ≤ 0 := by
    have hsub := hδ_sub v₃ 1 hv34.le le_rfl
    rw [hδ_23 v₃ (right_mem_Icc.mpr hv23.le), sub_zero] at hsub
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      ((alloc_intervalIntegrable M m1 (effDist M θ 0) (vs_effDist_monotoneOn θ 0) (fun u hu => effDist_nonneg θ 0 hu) hv34.le hβ1).sub
       (alloc_intervalIntegrable M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) (vs_effDist_monotoneOn θ (rivalIdx M)) (fun u hu => effDist_nonneg θ (rivalIdx M) hu) hv34.le hβ1))
      ((alloc_intervalIntegrable M m1 (effDist M θ 0) (vs_effDist_monotoneOn θ 0) (fun u hu => effDist_nonneg θ 0 hu) hβ1 le_rfl).sub
       (alloc_intervalIntegrable M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) (vs_effDist_monotoneOn θ (rivalIdx M)) (fun u hu => effDist_nonneg θ (rivalIdx M) hu) hβ1 le_rfl))
    have hc1 : ∫ t in v₃..β, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
        ∫ t in v₃..β, ((1 - qStar) ^ (M.n - 1) - (g2 t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ β := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t htβ ht; rw [uIoc_of_le (hβ0_bds.1.le.trans hβ.1)] at ht
      rw [alloc_in_pool M m1 _ hI0 ⟨(hα_bds.2.trans hv23).trans ht.1, lt_of_le_of_ne ht.2 htβ⟩]
      dsimp only [I0]
      have hpa : poolAvg M.n (M.A v₁) 1 = (1 - qStar) ^ (M.n - 1) := by
        calc poolAvg M.n (M.A v₁) 1 = poolAvg M.n (M.A v₁) (M.A 1) := by rw [M.A_one]
          _ = (1 - qStar) ^ (M.n - 1) := hqStar_pow.1.symm
      rw [hF1_α, hF1_β, hpa,
        alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ((hρ_lt_v1.le.trans (hv12.le.trans hv23.le)).trans ht.1.le))),
        hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans hβ1),
        hFriv_34 t ⟨ht.1.le, ht.2.trans hβ1⟩]
    have hc2 : ∫ t in β..1, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
        ∫ t in β..1, ((1 : ℝ) ^ (M.n - 1) - (g2 t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht; rw [uIoc_of_le hβ1] at ht
      rw [alloc_off_pools M m1 _ (hρα.trans (hαβ.le.trans ht.1.le)) (fun I hI => by
        simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
        intro h; linarith [h.2, ht.1]),
        hF1_34 t ⟨(hβ0_bds.1.le.trans hβ.1).trans ht.1.le, ht.2⟩,
        alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρα.trans (hαβ.le.trans ht.1.le)))),
        hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t ht.2,
        hFriv_34 t ⟨(hβ0_bds.1.le.trans hβ.1).trans ht.1.le, ht.2⟩]
    have hg2_int1 : IntervalIntegrable (fun t => (g2 t) ^ (M.n - 1)) volume v₃ β :=
      ((hg2_cont.mono (Icc_subset_Icc_right hβ1)).pow (M.n - 1)).intervalIntegrable_of_Icc (hβ0_bds.1.le.trans hβ.1)
    have hg2_int2 : IntervalIntegrable (fun t => (g2 t) ^ (M.n - 1)) volume β 1 :=
      ((hg2_cont.mono (Icc_subset_Icc_left (hβ0_bds.1.le.trans hβ.1))).pow (M.n - 1)).intervalIntegrable_of_Icc hβ1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg2_int1, intervalIntegral.integral_const, smul_eq_mul] at hc1
    rw [intervalIntegral.integral_sub intervalIntegrable_const hg2_int2, intervalIntegral.integral_const, smul_eq_mul] at hc2
    have hg2_add := intervalIntegral.integral_add_adjacent_intervals hg2_int1 hg2_int2
    have hβ0_mul : β₀ * ((1 : ℝ) ^ (M.n - 1) - (1 - qStar) ^ (M.n - 1)) =
        1 * (1 : ℝ) ^ (M.n - 1) - v₃ * (1 - qStar) ^ (M.n - 1) - ∫ v in v₃..1, (g2 v) ^ (M.n - 1) := by
      have h : β₀ * ((M.A 1) ^ (M.n - 1) - (1 - qStar) ^ (M.n - 1)) =
          1 * (M.A 1) ^ (M.n - 1) - v₃ * (1 - qStar) ^ (M.n - 1) - ∫ v in v₃..1, (g2 v) ^ (M.n - 1) :=
        div_mul_cancel₀ _ hβ_out.1.ne'
      rwa [M.A_one] at h
    have hδ1_eq : δ 1 = (β₀ - β) * ((1 : ℝ) ^ (M.n - 1) - (1 - qStar) ^ (M.n - 1)) := by linarith
    rw [hδ1_eq]
    have hden_pos : 0 < (1 : ℝ) ^ (M.n - 1) - (1 - qStar) ^ (M.n - 1) := by
      have := hβ_out.1; rwa [M.A_one] at this
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hβ.1) hden_pos.le
  -- Now verify `δ ≤ 0` everywhere on `[0, 1]`
  have hg1_cont : ContinuousOn g1 (Icc v₁ v₂) :=
    continuousOn_const.add (((M.F_continuousOn.mono (Icc_subset_Icc ha_lt_v1.le hv2_1)).sub continuousOn_const).div_const _)
  have hg1_mono : MonotoneOn g1 (Icc v₁ v₂) := fun x hx y hy hxy => by
    dsimp only [g1]
    have hF := M.F_strictMonoOn.monotoneOn ⟨ha_lt_v1.le.trans hx.1, hx.2.trans hv2_1⟩
      ⟨ha_lt_v1.le.trans hy.1, hy.2.trans hv2_1⟩ hxy
    linarith [div_le_div_of_nonneg_right (sub_le_sub_right hF (M.F v₁)) M.m_sub_one_pos_real.le]
  have hg2_mono : MonotoneOn g2 (Icc v₃ 1) := fun x hx y hy hxy => by
    dsimp only [g2]
    have hF := M.F_strictMonoOn.monotoneOn ⟨(ha_lt_v1.le.trans (hv12.le.trans hv23.le)).trans hx.1, hx.2⟩
      ⟨(ha_lt_v1.le.trans (hv12.le.trans hv23.le)).trans hy.1, hy.2⟩ hxy
    linarith [div_le_div_of_nonneg_right (sub_le_sub_right hF (M.F v₃)) M.m_sub_one_pos_real.le]
  have hδ_np : ∀ v ∈ Icc (0 : ℝ) 1, δ v ≤ 0 := fun v hv => by
    by_cases h1 : v ≤ v₁
    · rw [hδ_01 v ⟨hv.1, h1⟩]
    · push Not at h1
      by_cases h2 : v ≤ α
      · have hsub := hδ_sub v₁ v hv1_lt1.le hv.2
        rw [hδ_01 v₁ ⟨hv1_0, le_rfl⟩, sub_zero] at hsub
        have hc : ∫ t in v₁..v, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
            ∫ t in v₁..v, ((M.A v₁) ^ (M.n - 1) - (g1 t) ^ (M.n - 1)) := by
          apply intervalIntegral.integral_congr_ae
          have hne : ∀ᵐ t ∂volume, t ≠ α := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with t htα ht; rw [uIoc_of_le h1.le] at ht
          rw [alloc_off_pools M m1 _ (hρ_lt_v1.le.trans ht.1.le) (fun I hI => by
            simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
            intro h; linarith [h.1, lt_of_le_of_ne (ht.2.trans h2) htα]),
            hF1_12 t ⟨ht.1.le, (ht.2.trans h2).trans hα_bds.2.le⟩,
            alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρ_lt_v1.le.trans ht.1.le))),
            hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans hv.2),
            hFriv_12 t ⟨ht.1.le, (ht.2.trans h2).trans hα_bds.2.le⟩]
        have h0 : ∫ t in v₁..v, ((M.A v₁) ^ (M.n - 1) - (g1 t) ^ (M.n - 1)) ≤ ∫ _ in v₁..v, (0 : ℝ) := by
          apply intervalIntegral.integral_mono_on h1.le
            ((continuousOn_const.sub ((hg1_cont.mono (Icc_subset_Icc_right (h2.trans hα_bds.2.le))).pow (M.n - 1))).intervalIntegrable_of_Icc h1.le)
            intervalIntegrable_const
          intro t ht
          have hgle := hg1_mono (left_mem_Icc.mpr hv12.le) ⟨ht.1, ht.2.trans (h2.trans hα_bds.2.le)⟩ ht.1
          rw [hg1_v1] at hgle; dsimp only [Pi.sub_apply, Pi.pow_apply]
          linarith [pow_le_pow_left₀ (M.A_mem_Icc hv1_lt1.le).1 hgle (M.n - 1)]
        simp only [intervalIntegral.integral_zero] at h0; linarith
      · push Not at h2
        by_cases h3 : v ≤ v₂
        · have hsub := hδ_sub v v₂ hv.2 hv2_1
          rw [hδ_v2, zero_sub] at hsub
          have hc : ∫ t in v..v₂, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
              ∫ t in v..v₂, ((1 - qStar) ^ (M.n - 1) - (g1 t) ^ (M.n - 1)) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards with t ht; rw [uIoc_of_le h3] at ht
            rw [alloc_in_pool M m1 _ hI0 ⟨h2.trans ht.1, ht.2.trans_lt (hv23.trans (hβ0_bds.1.trans_le hβ.1))⟩]
            dsimp only [I0]
            have hpa : poolAvg M.n (M.A v₁) 1 = (1 - qStar) ^ (M.n - 1) := by
              calc poolAvg M.n (M.A v₁) 1 = poolAvg M.n (M.A v₁) (M.A 1) := by rw [M.A_one]
                _ = (1 - qStar) ^ (M.n - 1) := hqStar_pow.1.symm
            rw [hF1_α, hF1_β, hpa,
              alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ((hρ_lt_v1.le.trans h1.le).trans ht.1.le))),
              hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans hv2_1),
              hFriv_12 t ⟨h1.le.trans ht.1.le, ht.2⟩]
          have h0 : ∫ _ in v..v₂, (0 : ℝ) ≤ ∫ t in v..v₂, ((1 - qStar) ^ (M.n - 1) - (g1 t) ^ (M.n - 1)) := by
            apply intervalIntegral.integral_mono_on h3 intervalIntegrable_const
              ((continuousOn_const.sub ((hg1_cont.mono (Icc_subset_Icc_left h1.le)).pow (M.n - 1))).intervalIntegrable_of_Icc h3)
            intro t ht
            have hgle := hg1_mono ⟨h1.le.trans ht.1, ht.2⟩ (right_mem_Icc.mpr hv12.le) ht.2
            rw [hg1_v2] at hgle
            have hnn : 0 ≤ g1 t := by
              have := hg1_mono (left_mem_Icc.mpr hv12.le) ⟨h1.le.trans ht.1, ht.2⟩ (h1.le.trans ht.1)
              rw [hg1_v1] at this; exact (M.A_mem_Icc hv1_lt1.le).1.trans this
            dsimp only [Pi.sub_apply, Pi.pow_apply]
            linarith [pow_le_pow_left₀ hnn hgle (M.n - 1)]
          simp only [intervalIntegral.integral_zero] at h0; linarith
        · push Not at h3
          by_cases h4 : v ≤ v₃
          · rw [hδ_23 v ⟨h3.le, h4⟩]
          · push Not at h4
            by_cases h5 : v ≤ β
            · have hsub := hδ_sub v₃ v hv34.le hv.2
              rw [hδ_23 v₃ (right_mem_Icc.mpr hv23.le), sub_zero] at hsub
              have hc : ∫ t in v₃..v, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
                  ∫ t in v₃..v, ((1 - qStar) ^ (M.n - 1) - (g2 t) ^ (M.n - 1)) := by
                apply intervalIntegral.integral_congr_ae
                have hne : ∀ᵐ t ∂volume, t ≠ β := by simp [ae_iff, measure_singleton]
                filter_upwards [hne] with t htβ ht; rw [uIoc_of_le h4.le] at ht
                rw [alloc_in_pool M m1 _ hI0 ⟨(hα_bds.2.trans hv23).trans ht.1, lt_of_le_of_ne (ht.2.trans h5) htβ⟩]
                dsimp only [I0]
                have hpa : poolAvg M.n (M.A v₁) 1 = (1 - qStar) ^ (M.n - 1) := by
                  calc poolAvg M.n (M.A v₁) 1 = poolAvg M.n (M.A v₁) (M.A 1) := by rw [M.A_one]
                    _ = (1 - qStar) ^ (M.n - 1) := hqStar_pow.1.symm
                rw [hF1_α, hF1_β, hpa,
                  alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ((hρ_lt_v1.le.trans (hv12.le.trans hv23.le)).trans ht.1.le))),
                  hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t (ht.2.trans hv.2),
                  hFriv_34 t ⟨ht.1.le, ht.2.trans hv.2⟩]
              have h0 : ∫ t in v₃..v, ((1 - qStar) ^ (M.n - 1) - (g2 t) ^ (M.n - 1)) ≤ ∫ _ in v₃..v, (0 : ℝ) := by
                apply intervalIntegral.integral_mono_on h4.le
                  ((continuousOn_const.sub ((hg2_cont.mono (Icc_subset_Icc_right hv.2)).pow (M.n - 1))).intervalIntegrable_of_Icc h4.le)
                  intervalIntegrable_const
                intro t ht
                have hgle := hg2_mono (left_mem_Icc.mpr hv34.le) ⟨ht.1, ht.2.trans hv.2⟩ ht.1
                rw [hg2_v3] at hgle; dsimp only [Pi.sub_apply, Pi.pow_apply]
                linarith [pow_le_pow_left₀ hr_nn hgle (M.n - 1)]
              simp only [intervalIntegral.integral_zero] at h0; linarith
            · push Not at h5
              have hsub := hδ_sub v 1 hv.2 le_rfl
              have hc : ∫ t in v..1, (alloc M m1 (effDist M θ 0) t - alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
                  ∫ t in v..1, ((1 : ℝ) ^ (M.n - 1) - (g2 t) ^ (M.n - 1)) := by
                apply intervalIntegral.integral_congr_ae
                filter_upwards with t ht; rw [uIoc_of_le hv.2] at ht
                rw [alloc_off_pools M m1 _ (hρα.trans (hαβ.le.trans (h5.le.trans ht.1.le))) (fun I hI => by
                  simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
                  intro h; linarith [h.2, h5, ht.1]),
                  hF1_34 t ⟨h4.le.trans ht.1.le, ht.2⟩,
                  alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρα.trans (hαβ.le.trans (h5.le.trans ht.1.le))))),
                  hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) t ht.2,
                  hFriv_34 t ⟨h4.le.trans ht.1.le, ht.2⟩]
              have h0 : ∫ _ in v..1, (0 : ℝ) ≤ ∫ t in v..1, ((1 : ℝ) ^ (M.n - 1) - (g2 t) ^ (M.n - 1)) := by
                apply intervalIntegral.integral_mono_on hv.2 intervalIntegrable_const
                  ((continuousOn_const.sub ((hg2_cont.mono (Icc_subset_Icc_left h4.le)).pow (M.n - 1))).intervalIntegrable_of_Icc hv.2)
                intro t ht
                have hgle := hg2_mono ⟨h4.le.trans ht.1, ht.2⟩ (right_mem_Icc.mpr hv34.le) ht.2
                rw [hg2_1] at hgle
                have hnn : 0 ≤ g2 t := by
                  have := hg2_mono (left_mem_Icc.mpr hv34.le) ⟨h4.le.trans ht.1, ht.2⟩ (h4.le.trans ht.1)
                  rw [hg2_v3] at this; exact hr_nn.trans this
                dsimp only [Pi.sub_apply, Pi.pow_apply]
                linarith [pow_le_pow_left₀ hnn hgle (M.n - 1)]
              simp only [intervalIntegral.integral_zero] at h0; linarith
  refine ⟨hρα, hαβ, hβ1, θ, ?_, ?_⟩
  · -- Verify `IsSR`
    unfold IsSR; rw [ae_restrict_iff' measurableSet_Icc]
    have hne1 : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne1] with v hv1 hv j k hjpos
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hv.1, hv.2⟩
    have hriv_eq : ∀ i : Fin M.m, i ≠ 0 →
        surplus M (unilateralProfile M m1 ρ hρ0 hρ1 i) (effDist M θ i) v =
          surplus M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) v := fun i hi => by
      simp only [unilateralProfile, ite_eq_right_iff.mpr (fun h => absurd h hi)]
      unfold surplus; apply intervalIntegral.integral_congr
      intro u hu; rw [uIcc_of_le hv01.1] at hu
      rw [alloc_SPA, alloc_SPA, hFriv_sym i hi u (hu.2.trans hv.2),
        hFriv_sym (rivalIdx M) (rivalIdx_ne_zero M) u (hu.2.trans hv.2)]
    by_cases hj0 : j = 0
    · subst hj0
      have hδv0 : δ v = 0 := by
        by_cases h23 : v ∈ Ioo v₂ v₃
        · exact hδ_23 v (Ioo_subset_Icc_self h23)
        · by_cases h14 : v ∈ Ioo v₁ 1
          · exfalso; dsimp only [θ, bandVisit] at hjpos
            simp only [ite_true, h23, h14, ite_false, lt_self_iff_false] at hjpos
          · by_cases hle : v ≤ v₁
            · exact hδ_01 v ⟨hv01.1, hle⟩
            · push Not at hle
              exact absurd ⟨hle, lt_of_le_of_ne hv.2 hv1⟩ h14
      by_cases hk0 : k = 0
      · subst hk0; exact le_rfl
      · rw [hriv_eq k hk0]; simp only [unilateralProfile, ite_true]; dsimp only [δ] at hδv0; linarith
    · rw [hriv_eq j hj0]
      by_cases hk0 : k = 0
      · subst hk0; simp only [unilateralProfile, ite_true]
        have := hδ_np v hv01; dsimp only [δ] at this; linarith
      · rw [hriv_eq k hk0]
  · -- Verify `IsTopReachingBand M ρ α β θ v₁`
    refine ⟨hu0_lt, hv1_lt1, hα_bds.1.le, hβ1, fun v hv => hF1_01 v hv.2, ?_, ?_⟩
    · intro ε hε
      let u := (v₁ + min (min (v₁ + ε) 1) v₂) / 2
      have hmin_gt : v₁ < min (min (v₁ + ε) 1) v₂ := lt_min (lt_min (by linarith) hv1_lt1) hv12
      refine ⟨u, ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [min_le_left (min (v₁ + ε) 1) v₂]⟩, ?_⟩
      have hu_lt_v2 : u < v₂ := by dsimp [u]; linarith [min_le_right (min (v₁ + ε) 1) v₂]
      rw [hF1_12 u ⟨by dsimp [u]; linarith, hu_lt_v2.le⟩]
      have hFlt := M.F_strictMonoOn ⟨ha_lt_v1.le, hv1_lt1.le⟩ ⟨ha_lt_v1.le.trans (by dsimp [u]; linarith), hu_lt_v2.le.trans hv2_1⟩ (by dsimp [u]; linarith)
      unfold Market.A; linarith [div_lt_div_of_pos_right (sub_lt_sub_left hFlt 1) M.m_pos_real]
    · intro ε hε
      let u := (max (max v₁ (1 - ε)) v₃ + 1) / 2
      have hmax_lt : max (max v₁ (1 - ε)) v₃ < 1 := max_lt (max_lt hv1_lt1 (by linarith)) hv34
      refine ⟨u, ⟨by dsimp [u]; linarith [le_max_left (max v₁ (1 - ε)) v₃], by dsimp [u]; linarith⟩, ?_⟩
      have hu_gt_v3 : v₃ < u := by dsimp [u]; linarith [le_max_right (max v₁ (1 - ε)) v₃]
      have hu_lt1 : u < 1 := by dsimp [u]; linarith
      rw [hF1_34 u ⟨hu_gt_v3.le, hu_lt1.le⟩]
      have hFlt : M.F u < 1 := by
        rw [← M.hF_1]; exact M.F_strictMonoOn ⟨(ha_lt_v1.le.trans (hv12.le.trans hv23.le)).trans hu_gt_v3.le, hu_lt1.le⟩
          (right_mem_Icc.mpr M.ha1.le) hu_lt1
      unfold Market.A; linarith [div_pos (sub_pos.mpr hFlt) M.m_pos_real]

/-- **Theorem 4 Boundary Case (`ρ = 1`) for ALL `r₁ ∈ [0, 1)`**:
Extends `BindingReserves.theorem3_rho_one_fails` (which required `M.a < r₁ < 1`) to EVERY
`r₁ ∈ [0, 1)` (including `r₁ ∈ [0, M.a]`). -/
theorem theorem3_rho_one_fails_all_r1 {r₁ : ℝ} (hr1_0 : 0 ≤ r₁) (hr1_1 : r₁ < 1) :
    sellerRev M (SPA 1 zero_le_one le_rfl) (uniformVisit M) 0 = 0 ∧
    IsSR M (unilateralProfile M (SPA r₁ hr1_0 hr1_1.le) 1 zero_le_one le_rfl) (exclVisit M) ∧
    0 < sellerRev M (SPA r₁ hr1_0 hr1_1.le) (exclVisit M) 0 := by
  have hs0_eq : seller0 M = (0 : Fin M.m) := rfl
  have hR1_zero : sellerRev M (SPA 1 zero_le_one le_rfl) (uniformVisit M) 0 = 0 := by
    unfold sellerRev
    have h0 : ∫ v in M.a..1, payment M (SPA 1 zero_le_one le_rfl) (effDist M (uniformVisit M) 0) v *
        (uniformVisit M).θ 0 v * M.f v = ∫ _ in M.a..1, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      have hne1 : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hne1] with v hv1 hv
      rw [uIoc_of_le M.ha1.le] at hv
      have hvlt1 : v < 1 := lt_of_le_of_ne hv.2 hv1
      rw [payment_zero_of_lt_r M (SPA 1 zero_le_one le_rfl) _ (M.ha0.trans hv.1.le) hvlt1,
        zero_mul, zero_mul]
    rw [h0]; simp
  have hF0_excl : ∀ v ≤ 1, effDist M (exclVisit M) 0 v = M.F v := by
    intro v hv
    unfold effDist exclVisit; dsimp only
    rw [hs0_eq]; simp only [ite_true, one_mul]
    rw [M.integral_f hv le_rfl, M.hF_1]; ring
  have hs_riv_zero : ∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc (0 : ℝ) 1,
      surplus M (SPA 1 zero_le_one le_rfl) (effDist M (exclVisit M) j) v = 0 := by
    intro j _ v hv
    exact surplus_zero_of_le_r M (SPA 1 zero_le_one le_rfl) _ hv.1 hv.2
  have hSR : IsSR M (unilateralProfile M (SPA r₁ hr1_0 hr1_1.le) 1 zero_le_one le_rfl) (exclVisit M) := by
    unfold IsSR; rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards with v hv j k hjpos
    have hj0 : j = 0 := by
      by_contra hne
      dsimp only [exclVisit] at hjpos; rw [hs0_eq] at hjpos
      simp [hne] at hjpos
    subst hj0
    by_cases hk0 : k = 0
    · subst hk0; exact le_rfl
    · simp only [unilateralProfile, ite_true, ite_eq_right_iff.mpr (fun h => absurd h hk0)]
      rw [hs_riv_zero k hk0 v ⟨M.ha0.trans hv.1, hv.2⟩]
      unfold surplus
      exact intervalIntegral.integral_nonneg (M.ha0.trans hv.1) (fun u hu =>
        alloc_nonneg M _ _ (fun x hx => effDist_nonneg _ _ hx) (hu.2.trans hv.2))
  refine ⟨hR1_zero, hSR, ?_⟩
  unfold sellerRev
  apply mul_pos M.n_pos_real
  have hpay_pos : ∀ v ∈ Ioo (max r₁ M.a) 1,
      0 < payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v := by
    intro v hv
    have hvr : r₁ < v := (le_max_left _ _).trans_lt hv.1
    have hva : M.a < v := (le_max_right _ _).trans_lt hv.1
    unfold payment
    rw [alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hvr.le)),
      hF0_excl v hv.2.le,
      surplus_SPA_eq M r₁ hr1_0 hr1_1.le _ (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx)
        (M.ha0.trans hva.le) hv.2.le, max_eq_left hvr.le]
    have hcongr : ∫ t in r₁..v, (effDist M (exclVisit M) 0 t) ^ (M.n - 1) =
        ∫ t in r₁..v, (M.F t) ^ (M.n - 1) :=
      intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hvr.le] at ht; rw [hF0_excl t (ht.2.trans hv.2.le)])
    rw [hcongr]
    have hlt_int : ∫ t in r₁..v, (M.F t) ^ (M.n - 1) < (v - r₁) * (M.F v) ^ (M.n - 1) := by
      have hdiff : 0 < ∫ t in r₁..v, ((M.F v) ^ (M.n - 1) - (M.F t) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_pos hvr
        · exact continuousOn_const.sub ((M.F_continuousOn_Iic.mono (fun t (ht : t ∈ Icc r₁ v) => ht.2.trans hv.2.le)).pow _)
        · intro t ht
          have hFt := M.F_monotoneOn_Iic (ht.2.trans hv.2.le) hv.2.le ht.2
          exact sub_nonneg.mpr (pow_le_pow_left₀ (M.F_mem_Icc_Iic (ht.2.trans hv.2.le)).1 hFt _)
        · let mid := (max r₁ M.a + v) / 2
          have hmid_gt_r : r₁ < mid := (le_max_left r₁ M.a).trans_lt (by dsimp [mid]; linarith [hv.1])
          have hmid_gt_a : M.a < mid := (le_max_right r₁ M.a).trans_lt (by dsimp [mid]; linarith [hv.1])
          have hmid_lt_v : mid < v := by dsimp [mid]; linarith [hv.1]
          refine ⟨mid, ⟨hmid_gt_r.le, hmid_lt_v.le⟩, ?_⟩
          have hFlt := M.F_strictMonoOn ⟨hmid_gt_a.le, hmid_lt_v.le.trans hv.2.le⟩ ⟨hva.le, hv.2.le⟩ hmid_lt_v
          exact sub_pos.mpr (pow_lt_pow_left₀ hFlt (M.F_mem_Icc_Iic (hmid_lt_v.le.trans hv.2.le)).1
            (by have := M.hn; omega))
      have hint_F : IntervalIntegrable (fun t => (M.F t) ^ (M.n - 1)) volume r₁ v :=
        ((M.F_continuousOn_Iic.mono (fun t (ht : t ∈ Icc r₁ v) => ht.2.trans hv.2.le)).pow _).intervalIntegrable_of_Icc hvr.le
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_F,
        intervalIntegral.integral_const, smul_eq_mul] at hdiff
      linarith
    have hr1_nn : 0 ≤ r₁ * (M.F v) ^ (M.n - 1) := mul_nonneg hr1_0 (pow_nonneg (M.F_mem_Icc_Iic hv.2.le).1 _)
    linarith
  have hpay_nn : ∀ v ∈ Icc M.a 1, 0 ≤ payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v := by
    intro v hv
    by_cases hlt : v < r₁
    · rw [payment_zero_of_lt_r M (SPA r₁ hr1_0 hr1_1.le) _ (M.ha0.trans hv.1) hlt]
    · push Not at hlt
      unfold payment
      rw [alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hlt)),
        surplus_SPA_eq M r₁ hr1_0 hr1_1.le _ (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx)
          (M.ha0.trans hv.1) hv.2, max_eq_left hlt]
      have hle_int : ∫ t in r₁..v, (effDist M (exclVisit M) 0 t) ^ (M.n - 1) ≤
          (v - r₁) * (effDist M (exclVisit M) 0 v) ^ (M.n - 1) := by
        have h1 : ∫ t in r₁..v, (effDist M (exclVisit M) 0 t) ^ (M.n - 1) ≤
            ∫ _ in r₁..v, (effDist M (exclVisit M) 0 v) ^ (M.n - 1) :=
          intervalIntegral.integral_mono_on hlt
            (((effDist_continuousOn _ _).mono (fun t (ht : t ∈ Icc r₁ v) => ht.2.trans hv.2)).pow _
              |>.intervalIntegrable_of_Icc hlt)
            intervalIntegrable_const
            (fun t ht => pow_le_pow_left₀ (effDist_nonneg _ _ (ht.2.trans hv.2))
              (vs_effDist_monotoneOn _ _ (ht.2.trans hv.2) hv.2 ht.2) _)
        simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
      have hr1_nn : 0 ≤ r₁ * (effDist M (exclVisit M) 0 v) ^ (M.n - 1) :=
        mul_nonneg hr1_0 (pow_nonneg (effDist_nonneg _ _ hv.2) _)
      linarith
  have hpay_cont_top : ContinuousOn (fun v => payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v *
      (exclVisit M).θ 0 v * M.f v) (Icc (max r₁ M.a) 1) := by
    have hsub : Icc (max r₁ M.a) 1 ⊆ Icc M.a 1 := Icc_subset_Icc_left (le_max_right _ _)
    have halloc_c : ContinuousOn (alloc M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0)) (Icc (max r₁ M.a) 1) :=
      (((effDist_continuousOn (exclVisit M) 0).mono Icc_subset_Iic_self).pow (M.n - 1)).congr (fun v hv => by
        rw [alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ((le_max_left _ _).trans hv.1)))]; rfl)
    have hsurp_c : ContinuousOn (surplus M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0)) (Icc (max r₁ M.a) 1) :=
      (surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx)
        (fun x hx => effDist_le_one _ _ hx)).mono Icc_subset_Iic_self
    have hθ_c : ContinuousOn (fun v => (exclVisit M).θ 0 v) (Icc (max r₁ M.a) 1) := by
      dsimp only [exclVisit]; rw [hs0_eq]; simp only [ite_true]; exact continuousOn_const
    exact (((continuousOn_id.mul halloc_c).sub hsurp_c).mul hθ_c).mul (M.hf_cont.mono hsub)
  have hmax_lt1 : max r₁ M.a < 1 := max_lt hr1_1 M.ha1
  have htop_pos : 0 < ∫ v in (max r₁ M.a)..1,
      payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v * (exclVisit M).θ 0 v * M.f v := by
    apply intervalIntegral.integral_pos hmax_lt1 hpay_cont_top
    · intro v hv
      have hθ1 : (exclVisit M).θ 0 v = 1 := by dsimp only [exclVisit]; rw [hs0_eq]; simp
      rw [hθ1, mul_one]
      exact mul_nonneg (hpay_nn v ⟨(le_max_right _ _).trans hv.1.le, hv.2⟩) (M.f_nonneg_Iic hv.2)
    · let mid := (max r₁ M.a + 1) / 2
      have hmid_oo : mid ∈ Ioo (max r₁ M.a) 1 := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      refine ⟨mid, Ioo_subset_Icc_self hmid_oo, ?_⟩
      have hθ1 : (exclVisit M).θ 0 mid = 1 := by dsimp only [exclVisit]; rw [hs0_eq]; simp
      rw [hθ1, mul_one]
      exact mul_pos (hpay_pos mid hmid_oo) (M.hf_pos mid ⟨(le_max_right _ _).trans hmid_oo.1.le, hmid_oo.2.le⟩)
  have hlo_zero : ∫ v in M.a..(max r₁ M.a),
      payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v * (exclVisit M).θ 0 v * M.f v = 0 := by
    by_cases hra : r₁ ≤ M.a
    · rw [max_eq_right hra, intervalIntegral.integral_same]
    · push Not at hra
      rw [max_eq_left hra.le]
      have hc : ∫ v in M.a..r₁,
          payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v * (exclVisit M).θ 0 v * M.f v =
          ∫ _ in M.a..r₁, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        have hner : ∀ᵐ v ∂volume, v ≠ r₁ := by simp [ae_iff, measure_singleton]
        filter_upwards [hner] with v hvr hv
        rw [uIoc_of_le hra.le] at hv
        rw [payment_zero_of_lt_r M (SPA r₁ hr1_0 hr1_1.le) _ (M.ha0.trans hv.1.le)
          (lt_of_le_of_ne hv.2 hvr), zero_mul, zero_mul]
      rw [hc]; simp
  have hint_lo : IntervalIntegrable (fun v => payment M (SPA r₁ hr1_0 hr1_1.le)
      (effDist M (exclVisit M) 0) v * (exclVisit M).θ 0 v * M.f v) volume M.a (max r₁ M.a) := by
    by_cases hra : r₁ ≤ M.a
    · rw [max_eq_right hra]
    · push Not at hra; rw [max_eq_left hra.le]
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ v ∂(volume.restrict (uIoc M.a r₁)),
        (0 : ℝ) = payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) 0) v * (exclVisit M).θ 0 v * M.f v
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hner : ∀ᵐ v ∂volume, v ≠ r₁ := by simp [ae_iff, measure_singleton]
      filter_upwards [hner] with v hvr hv
      rw [uIoc_of_le hra.le] at hv
      rw [payment_zero_of_lt_r M (SPA r₁ hr1_0 hr1_1.le) _ (M.ha0.trans hv.1.le)
        (lt_of_le_of_ne hv.2 hvr), zero_mul, zero_mul]
  have hint_hi : IntervalIntegrable (fun v => payment M (SPA r₁ hr1_0 hr1_1.le)
      (effDist M (exclVisit M) 0) v * (exclVisit M).θ 0 v * M.f v) volume (max r₁ M.a) 1 :=
    hpay_cont_top.intervalIntegrable_of_Icc hmax_lt1.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_lo hint_hi, hlo_zero, zero_add]
  exact htop_pos

end VisitStageWrappers

/-! ### Part 2: Lemma R5.2 + Bug Fix for `Sharpness.lean:1375` + End-to-End Prop. C.1 & Thm. 3(i) -/

section PropC1BugFixAndEndToEnd

/-- **Lemma R5.2 (`propC1_no_secondary_components`)**:
When seller `0` posts a single interior pool `m1 = singlePoolMech ρ α β` with
`max ρ M.a < α < β < 1` against rivals at `SPA(ρ)` and `θ` is `IsSR`, NO maximal open
component `(y₁, y₂)` of `{u ∈ Ioo (max ρ M.a) 1 | σ u < 0}` is disjoint from `(α, β)`.
Handles both `ρ < M.a` and `M.a ≤ ρ` cleanly via `σ(ρ) = 0`. -/
theorem propC1_no_secondary_components (M : Market)
    {ρ α β : ℝ} (hρ0 : 0 ≤ ρ) (hvlo_α : max ρ M.a < α) (hαβ : α < β) (hβ1 : β < 1)
    {θ : VisitStrategy M}
    (hSR : IsSR M (unilateralProfile M
      (singlePoolMech ρ α β hρ0 ((le_max_left ρ M.a).trans hvlo_α.le) hαβ hβ1.le)
      ρ hρ0 ((le_max_left ρ M.a).trans (hvlo_α.le.trans (hαβ.le.trans hβ1.le)))) θ)
    {y₁ y₂ : ℝ} (hy1_lo : max ρ M.a ≤ y₁) (hy12 : y₁ < y₂) (hy2_1 : y₂ ≤ 1)
    (hneg : ∀ u ∈ Ioo y₁ y₂,
      sigma M (singlePoolMech ρ α β hρ0 ((le_max_left ρ M.a).trans hvlo_α.le) hαβ hβ1.le)
        ρ hρ0 ((le_max_left ρ M.a).trans (hvlo_α.le.trans (hαβ.le.trans hβ1.le))) θ u < 0)
    (hleft : y₁ = max ρ M.a ∨
      sigma M (singlePoolMech ρ α β hρ0 ((le_max_left ρ M.a).trans hvlo_α.le) hαβ hβ1.le)
        ρ hρ0 ((le_max_left ρ M.a).trans (hvlo_α.le.trans (hαβ.le.trans hβ1.le))) θ y₁ = 0)
    (hright : y₂ = 1 ∨
      sigma M (singlePoolMech ρ α β hρ0 ((le_max_left ρ M.a).trans hvlo_α.le) hαβ hβ1.le)
        ρ hρ0 ((le_max_left ρ M.a).trans (hvlo_α.le.trans (hαβ.le.trans hβ1.le))) θ y₂ = 0) :
    α < y₂ ∧ y₁ < β := by
  have hρα : ρ ≤ α := (le_max_left ρ M.a).trans hvlo_α.le
  have hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1.le)
  let m1 := singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le
  let σ := sigma M m1 ρ hρ0 hρ1 θ
  have hmin : min m1.r ρ = ρ := min_self ρ
  have hu0_eq : max (max m1.r ρ) M.a = max ρ M.a := by simp [m1, singlePoolMech]
  have hσ_np : ∀ v ∈ Icc ρ 1, σ v ≤ 0 := by
    have h := (prop2_sigma_pos_initial M m1 ρ hρ0 hρ1 hSR).1 le_rfl
    rwa [hmin] at h
  have hσ_ρ : σ ρ = 0 := by
    have h := sigma_zero_at_rmin M m1 ρ hρ0 hρ1 hSR
    rwa [hmin] at h
  have hsym := (prop2_rival_symmetry M m1 ρ hρ0 hρ1 hSR).2 (rivalIdx M) (rivalIdx_ne_zero M)
  have hFriv_strict : ∀ c d : ℝ, max ρ M.a ≤ c → c < d → d ≤ 1 →
      (∀ u ∈ Icc c d, effDist M θ 0 u = effDist M θ 0 c) →
      ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x < y →
        effDist M θ (rivalIdx M) x < effDist M θ (rivalIdx M) y := by
    intro c d hc hcd hd hF1c x hx y hy hxy
    rw [hsym x ⟨(le_max_left _ _).trans (hc.trans hx.1), hx.2.trans hd⟩,
        hsym y ⟨(le_max_left _ _).trans (hc.trans hy.1), hy.2.trans hd⟩]
    unfold FrivOf
    rw [hF1c x hx, hF1c y hy]
    have hFlt := M.F_strictMonoOn ⟨(le_max_right _ _).trans (hc.trans hx.1), hx.2.trans hd⟩
      ⟨(le_max_right _ _).trans (hc.trans hy.1), hy.2.trans hd⟩ hxy
    linarith [div_lt_div_of_pos_right (sub_lt_sub_left hFlt (effDist M θ 0 c)) M.m_sub_one_pos_real]
  by_contra hdisj
  have hor : y₂ ≤ α ∨ β ≤ y₁ := by
    by_contra h; push Not at h; exact hdisj h
  -- Case 1: interior dip (`σ y₁ = 0` and `σ y₂ = 0`) is directly ruled out by `prop2_no_dip_without_endpoint`
  have hno_both_zero : σ y₁ = 0 → σ y₂ = 0 → False := fun h1 h2 =>
    prop2_no_dip_without_endpoint M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ hy1_lo) hy12 hy2_1 h1 h2 hneg
      (fun I hI => by
        simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
        rcases hor with hle | hge
        · exact ⟨fun h => by linarith [h.2], fun h => by linarith [h.2, hαβ]⟩
        · exact ⟨fun h => by linarith [h.1, hαβ], fun h => by linarith [h.1]⟩)
  rcases hor with hle | hge
  · -- Subcase A: `y₂ ≤ α`, so `y₂ < 1`, hence `σ y₂ = 0`; thus `y₁ = max ρ M.a` (else `hno_both_zero`)
    have hσy2 : σ y₂ = 0 := hright.resolve_left (by linarith)
    have hy1_eq : y₁ = max ρ M.a := by
      rcases hleft with h1 | h2
      · exact h1
      · exact absurd (hno_both_zero h2 hσy2) id
    -- On `[ρ, y₂]`, `F₁` is constant (`= F₁ y₂`), no pool meets `(ρ, y₂)`, and `F_riv` is nondecreasing
    -- on `[ρ, y₂]` and strictly increasing on `[y₁, y₂]`!
    have hF1_const_12 : ∀ u ∈ Icc y₁ y₂, effDist M θ 0 u = effDist M θ 0 y₂ := fun u hu =>
      (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR hy12.le hy2_1 hneg).2 u hu y₂ (right_mem_Icc.mpr hy12.le)
    have hF1_const_ρ2 : ∀ u ∈ Icc ρ y₂, effDist M θ 0 u = effDist M θ 0 y₂ := by
      intro u hu
      by_cases huy : y₁ ≤ u
      · exact hF1_const_12 u ⟨huy, hu.2⟩
      · push Not at huy
        have hua : u ≤ M.a := by
          rw [hy1_eq] at huy
          rcases le_total ρ M.a with h | h
          · rw [max_eq_right h] at huy; exact huy.le
          · rw [max_eq_left h] at huy; linarith [hu.1]
        have hy1_a : y₁ = M.a := by
          rw [hy1_eq] at huy ⊢
          exact max_eq_right (hu.1.trans hua)
        rw [effDist_const_below_a θ 0 hua, ← hy1_a]
        exact hF1_const_12 y₁ (left_mem_Icc.mpr hy12.le)
    let c := (effDist M θ 0 y₂) ^ (M.n - 1)
    let mid := (y₁ + y₂) / 2
    have hmid_oo : mid ∈ Ioo y₁ y₂ := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    have hσ_mid : σ mid < 0 := hneg mid hmid_oo
    have hρ_le_y1 : ρ ≤ y₁ := (le_max_left ρ M.a).trans hy1_lo
    have hmid_0 : 0 ≤ mid := hρ0.trans (hρ_le_y1.trans hmid_oo.1.le)
    have hmid_1 : mid ≤ 1 := hmid_oo.2.le.trans hy2_1
    have hFriv_mono := vs_effDist_monotoneOn θ (rivalIdx M)
    have hFriv_strict_12 := hFriv_strict y₁ y₂ hy1_lo hy12 hy2_1
      (fun u hu => by rw [hF1_const_12 u hu, hF1_const_12 y₁ (left_mem_Icc.mpr hy12.le)])
    -- Left integral: `σ mid = ∫ ρ..mid (c - F_riv^(n-1)) > (mid - ρ) * (c - F_riv(mid)^(n-1))`
    have hleft_gt : (mid - ρ) * (c - (effDist M θ (rivalIdx M) mid) ^ (M.n - 1)) < σ mid := by
      have hsub := sigma_sub M m1 ρ hρ0 hρ1 hSR hρ0 hρ1 hmid_0 hmid_1
      rw [show sigma M m1 ρ hρ0 hρ1 θ ρ = 0 from hσ_ρ, sub_zero] at hsub
      have hc_eq : ∫ t in ρ..mid, (alloc M m1 (effDist M θ 0) t -
          alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
          ∫ t in ρ..mid, (c - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht; rw [uIoc_of_le (hρ_le_y1.trans hmid_oo.1.le)] at ht
        rw [alloc_off_pools M m1 _ ht.1.le (fun I hI => by
          simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
          intro h; linarith [h.1, ht.2, hmid_oo.2, hle]),
          hF1_const_ρ2 t ⟨ht.1.le, ht.2.trans hmid_oo.2.le⟩,
          alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht.1.le))]
      have hpos_diff : 0 < ∫ t in ρ..mid, ((effDist M θ (rivalIdx M) mid) ^ (M.n - 1) -
          (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_pos (hρ_le_y1.trans_lt hmid_oo.1)
        · exact continuousOn_const.sub (((effDist_continuousOn θ (rivalIdx M)).mono
            (fun t (ht : t ∈ Icc ρ mid) => ht.2.trans hmid_1)).pow _)
        · intro t ht
          exact sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ _ (ht.2.trans hmid_1))
            (hFriv_mono (ht.2.trans hmid_1) hmid_1 ht.2) _)
        · refine ⟨y₁, ⟨hρ_le_y1, hmid_oo.1.le⟩, ?_⟩
          have hlt := hFriv_strict_12 y₁ (left_mem_Icc.mpr hy12.le) mid (Ioo_subset_Icc_self hmid_oo) hmid_oo.1
          exact sub_pos.mpr (pow_lt_pow_left₀ hlt (effDist_nonneg θ _ (hy12.le.trans hy2_1))
            (by have := M.hn; omega))
      have hint_F : IntervalIntegrable (fun t => (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) volume ρ mid :=
        (((effDist_continuousOn θ (rivalIdx M)).mono (fun t (ht : t ∈ Icc ρ mid) => ht.2.trans hmid_1)).pow _).intervalIntegrable_of_Icc (hρ_le_y1.trans hmid_oo.1.le)
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_F,
        intervalIntegral.integral_const, smul_eq_mul] at hpos_diff
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_F,
        intervalIntegral.integral_const, smul_eq_mul] at hc_eq
      dsimp only [σ]; linarith
    -- Right integral: `0 - σ mid = ∫ mid..y₂ (c - F_riv^(n-1)) < (y₂ - mid) * (c - F_riv(mid)^(n-1))`
    have hright_lt : -σ mid < (y₂ - mid) * (c - (effDist M θ (rivalIdx M) mid) ^ (M.n - 1)) := by
      have hsub := sigma_sub M m1 ρ hρ0 hρ1 hSR hmid_0 hmid_1 (hmid_0.trans hmid_oo.2.le) hy2_1
      rw [show sigma M m1 ρ hρ0 hρ1 θ y₂ = 0 from hσy2, zero_sub] at hsub
      have hc_eq : ∫ t in mid..y₂, (alloc M m1 (effDist M θ 0) t -
          alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
          ∫ t in mid..y₂, (c - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with t ht; rw [uIoc_of_le hmid_oo.2.le] at ht
        rw [alloc_off_pools M m1 _ ((hρ_le_y1.trans hmid_oo.1.le).trans ht.1.le) (fun I hI => by
          simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
          intro h; linarith [h.1, ht.2, hle]),
          hF1_const_ρ2 t ⟨(hρ_le_y1.trans hmid_oo.1.le).trans ht.1.le, ht.2⟩,
          alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ((hρ_le_y1.trans hmid_oo.1.le).trans ht.1.le)))]
      have hpos_diff : 0 < ∫ t in mid..y₂, ((effDist M θ (rivalIdx M) t) ^ (M.n - 1) -
          (effDist M θ (rivalIdx M) mid) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_pos hmid_oo.2
        · exact (((effDist_continuousOn θ (rivalIdx M)).mono
            (fun t (ht : t ∈ Icc mid y₂) => ht.2.trans hy2_1)).pow _).sub continuousOn_const
        · intro t ht
          exact sub_nonneg.mpr (pow_le_pow_left₀ (effDist_nonneg θ _ hmid_1)
            (hFriv_mono hmid_1 (ht.2.trans hy2_1) ht.1.le) _)
        · refine ⟨y₂, right_mem_Icc.mpr hmid_oo.2.le, ?_⟩
          have hlt := hFriv_strict_12 mid (Ioo_subset_Icc_self hmid_oo) y₂ (right_mem_Icc.mpr hy12.le) hmid_oo.2
          exact sub_pos.mpr (pow_lt_pow_left₀ hlt (effDist_nonneg θ _ hmid_1) (by have := M.hn; omega))
      have hint_F : IntervalIntegrable (fun t => (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) volume mid y₂ :=
        (((effDist_continuousOn θ (rivalIdx M)).mono (fun t (ht : t ∈ Icc mid y₂) => ht.2.trans hy2_1)).pow _).intervalIntegrable_of_Icc hmid_oo.2.le
      rw [intervalIntegral.integral_sub hint_F intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hpos_diff
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_F,
        intervalIntegral.integral_const, smul_eq_mul] at hc_eq
      dsimp only [σ]; linarith
    have h1 : c - (effDist M θ (rivalIdx M) mid) ^ (M.n - 1) < 0 := by
      nlinarith [sub_pos.mpr (hρ_le_y1.trans_lt hmid_oo.1)]
    have h2 : 0 < c - (effDist M θ (rivalIdx M) mid) ^ (M.n - 1) := by
      nlinarith [sub_pos.mpr hmid_oo.2]
    linarith
  · -- Subcase B: `β ≤ y₁`, so `max ρ M.a < y₁`, hence `σ y₁ = 0`, and `y₂ = 1` (else `hno_both_zero`)
    have hσy1 : σ y₁ = 0 := hleft.resolve_left (by linarith)
    have hy2_eq : y₂ = 1 := by
      rcases hright with h1 | h2
      · exact h1
      · exact absurd (hno_both_zero hσy1 h2) id
    subst hy2_eq
    have hF1_eq1 : ∀ u ∈ Icc y₁ 1, effDist M θ 0 u = 1 := fun u hu => by
      rw [(prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR hy12.le le_rfl hneg).2 u hu 1 (right_mem_Icc.mpr hy12.le),
        vs_effDist_one]
    have hsub := sigma_sub M m1 ρ hρ0 hρ1 hSR (hρ0.trans ((le_max_left _ _).trans hy1_lo)) hy12.le zero_le_one le_rfl
    rw [show sigma M m1 ρ hρ0 hρ1 θ y₁ = 0 from hσy1, sub_zero] at hsub
    have hc_eq : ∫ t in y₁..1, (alloc M m1 (effDist M θ 0) t -
        alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
        ∫ t in y₁..1, (1 - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with t ht; rw [uIoc_of_le hy12.le] at ht
      rw [alloc_off_pools M m1 _ (((le_max_left _ _).trans hy1_lo).trans ht.1.le) (fun I hI => by
        simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
        intro h; linarith [h.2, hge, ht.1]),
        hF1_eq1 t ⟨ht.1.le, ht.2⟩, one_pow,
        alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (((le_max_left _ _).trans hy1_lo).trans ht.1.le)))]
    have hpos_int : 0 < ∫ t in y₁..1, (1 - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_pos hy12
      · exact continuousOn_const.sub (((effDist_continuousOn θ (rivalIdx M)).mono
          (fun t (ht : t ∈ Icc y₁ 1) => ht.2)).pow _)
      · intro t ht
        linarith [pow_le_one₀ (effDist_nonneg θ (rivalIdx M) ht.2) (effDist_le_one θ (rivalIdx M) ht.2) (n := M.n - 1)]
      · refine ⟨y₁, left_mem_Icc.mpr hy12.le, ?_⟩
        rw [hsym y₁ ⟨(le_max_left _ _).trans hy1_lo, hy12.le⟩]
        unfold FrivOf; rw [hF1_eq1 y₁ (left_mem_Icc.mpr hy12.le)]
        have hFlt1 : M.F y₁ < 1 := by
          rw [← M.hF_1]; exact M.F_strictMonoOn ⟨(le_max_right _ _).trans hy1_lo, hy12.le⟩
            (right_mem_Icc.mpr M.ha1.le) hy12
        have hFr_lt1 : 1 - (1 - M.F y₁) / ((M.m : ℝ) - 1) < 1 := by
          linarith [div_pos (sub_pos.mpr hFlt1) M.m_sub_one_pos_real]
        have hFr_nn : 0 ≤ 1 - (1 - M.F y₁) / ((M.m : ℝ) - 1) := by
          have := effDist_nonneg θ (rivalIdx M) hy12.le
          rw [hsym y₁ ⟨(le_max_left _ _).trans hy1_lo, hy12.le⟩] at this
          unfold FrivOf at this; rwa [hF1_eq1 y₁ (left_mem_Icc.mpr hy12.le)] at this
        have hpow_lt1 : (1 - (1 - M.F y₁) / ((M.m : ℝ) - 1)) ^ (M.n - 1) < 1 := by
          simpa only [one_pow] using pow_lt_pow_left₀ hFr_lt1 hFr_nn (by have := M.hn; omega)
        linarith
    have hσ1_pos : 0 < σ 1 := by dsimp only [σ]; linarith
    linarith [hσ_np 1 ⟨hρ1, le_rfl⟩]

/-- **Proposition C.1 Bug-Free From `IsSR` (`propC1_narrow_pool_induces_interior_band_from_isSR`)**:
Replaces the axiomatized hypothesis `hσ_v1 : σ v₁ = 0` in `Sharpness.lean:1375` by proving
directly from `IsSR` (with ZERO axiomatized fields!) that every narrow single pool
`(α, β) ⊂ (max ρ M.a, 1)` with `F(β) - F(α) < min((1 - F(β))/m, (F(α) - F(max ρ M.a))/m)`
induces an interior band `IsInteriorBand M ρ α β θ v₁ v₄` with width
`(F(v₄) - F(v₁)) / m ≤ F(β) - F(α)`. Handles both `ρ < M.a` (via `σ(a) = (a - ρ)(F₁(a)^{n-1} - F_riv(a)^{n-1})`)
and `M.a ≤ ρ` cleanly! -/
theorem propC1_narrow_pool_induces_interior_band_from_isSR (M : Market)
    {ρ α β : ℝ} (hρ0 : 0 ≤ ρ) (hvlo_α : max ρ M.a < α) (hαβ : α < β) (hβ1 : β < 1)
    (hη1 : M.F β - M.F α < (1 - M.F β) / (M.m : ℝ))
    (hη2 : M.F β - M.F α < (M.F α - M.F (max ρ M.a)) / (M.m : ℝ))
    {θ : VisitStrategy M}
    (hSR : IsSR M (unilateralProfile M
      (singlePoolMech ρ α β hρ0 ((le_max_left ρ M.a).trans hvlo_α.le) hαβ hβ1.le)
      ρ hρ0 ((le_max_left ρ M.a).trans (hvlo_α.le.trans (hαβ.le.trans hβ1.le)))) θ) :
    ∃ v₁ v₄ : ℝ,
      IsInteriorBand M ρ α β θ v₁ v₄ ∧
      (M.F v₄ - M.F v₁) / (M.m : ℝ) ≤ M.F β - M.F α := by
  set v_lo := max ρ M.a
  set η_p := M.F β - M.F α
  have hρα : ρ ≤ α := (le_max_left ρ M.a).trans hvlo_α.le
  have hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1.le)
  have ha_vlo : M.a ≤ v_lo := le_max_right ρ M.a
  have hρ_vlo : ρ ≤ v_lo := le_max_left ρ M.a
  let m1 := singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le
  let σ := sigma M m1 ρ hρ0 hρ1 θ
  have hmin : min m1.r ρ = ρ := min_self ρ
  have hu0_eq : max (max m1.r ρ) M.a = v_lo := by simp [m1, singlePoolMech, v_lo]
  have hσ_np : ∀ v ∈ Icc ρ 1, σ v ≤ 0 := by
    have h := (prop2_sigma_pos_initial M m1 ρ hρ0 hρ1 hSR).1 le_rfl
    rwa [hmin] at h
  have hσ_ρ : σ ρ = 0 := by
    have h := sigma_zero_at_rmin M m1 ρ hρ0 hρ1 hSR
    rwa [hmin] at h
  have hσ_cont : ContinuousOn σ (Icc v_lo 1) :=
    (sigma_continuousOn M m1 ρ hρ0 hρ1 hSR).mono (Icc_subset_Icc (hρ0.trans hρ_vlo) le_rfl)
  have hsym := (prop2_rival_symmetry M m1 ρ hρ0 hρ1 hSR).2 (rivalIdx M) (rivalIdx_ne_zero M)
  -- Helper: maximal negative component `(L x, R x)` of any `x ∈ Ioo v_lo 1` with `σ x < 0`
  let L : ℝ → ℝ := fun x => sSup ({v_lo} ∪ {v ∈ Icc v_lo x | 0 ≤ σ v})
  let R : ℝ → ℝ := fun x => sInf ({1} ∪ {v ∈ Icc x 1 | 0 ≤ σ v})
  have hcomp : ∀ x ∈ Ioo v_lo 1, σ x < 0 →
      v_lo ≤ L x ∧ L x < x ∧ x < R x ∧ R x ≤ 1 ∧
      (∀ t ∈ Ioo (L x) (R x), σ t < 0) ∧
      (L x = v_lo ∨ σ (L x) = 0) ∧ (R x = 1 ∨ σ (R x) = 0) ∧
      (α ∈ Ioo (L x) (R x) ∨ β ∈ Ioo (L x) (R x)) := by
    intro x hx hσx
    let SL : Set ℝ := {v_lo} ∪ {v ∈ Icc v_lo x | 0 ≤ σ v}
    let SR : Set ℝ := {1} ∪ {v ∈ Icc x 1 | 0 ≤ σ v}
    have hSL_cl : IsClosed SL := isClosed_singleton.union
      ((hσ_cont.mono (Icc_subset_Icc_right hx.2.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have hSR_cl : IsClosed SR := isClosed_singleton.union
      ((hσ_cont.mono (Icc_subset_Icc_left hx.1.le)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    have hL_in : L x ∈ SL := by
      rw [← hSL_cl.closure_eq]
      exact csSup_mem_closure ⟨v_lo, Or.inl rfl⟩ ⟨x, fun v hv => by rcases hv with rfl | ⟨h, _⟩; exact hx.1.le; exact h.2⟩
    have hR_in : R x ∈ SR := by
      rw [← hSR_cl.closure_eq]
      exact csInf_mem_closure ⟨1, Or.inl rfl⟩ ⟨x, fun v hv => by rcases hv with rfl | ⟨h, _⟩; exact hx.2.le; exact h.1⟩
    have hL_ge : v_lo ≤ L x := le_csSup ⟨x, fun v hv => by rcases hv with rfl | ⟨h, _⟩; exact hx.1.le; exact h.2⟩ (Or.inl rfl)
    have hL_lt : L x < x := lt_of_le_of_ne
      (csSup_le ⟨v_lo, Or.inl rfl⟩ (fun v hv => by rcases hv with rfl | ⟨h, _⟩; exact hx.1.le; exact h.2))
      (fun h => by rw [h] at hL_in; rcases hL_in with h1 | ⟨_, h2⟩; linarith [hx.1, mem_singleton_iff.mp h1]; linarith)
    have hR_gt : x < R x := lt_of_le_of_ne
      (le_csInf ⟨1, Or.inl rfl⟩ (fun v hv => by rcases hv with rfl | ⟨h, _⟩; exact hx.2.le; exact h.1))
      (fun h => by rw [← h] at hR_in; rcases hR_in with h1 | ⟨_, h2⟩; linarith [hx.2, mem_singleton_iff.mp h1]; linarith)
    have hR_le : R x ≤ 1 := csInf_le ⟨x, fun v hv => by rcases hv with rfl | ⟨h, _⟩; exact hx.2.le; exact h.1⟩ (Or.inl rfl)
    have hneg_LR : ∀ t ∈ Ioo (L x) (R x), σ t < 0 := by
      intro t ht; by_contra hge; push Not at hge
      rcases le_total t x with h | h
      · exact not_le.mpr ht.1 (le_csSup ⟨x, fun v hv => by rcases hv with rfl | ⟨h', _⟩; exact hx.1.le; exact h'.2⟩
          (Or.inr ⟨⟨hL_ge.trans ht.1.le, h⟩, hge⟩))
      · exact not_le.mpr ht.2 (csInf_le ⟨x, fun v hv => by rcases hv with rfl | ⟨h', _⟩; exact hx.2.le; exact h'.1⟩
          (Or.inr ⟨⟨h, ht.2.le.trans hR_le⟩, hge⟩))
    have hL_end : L x = v_lo ∨ σ (L x) = 0 := by
      rcases hL_in with h1 | ⟨h1, h2⟩
      · exact Or.inl (mem_singleton_iff.mp h1)
      · exact Or.inr (le_antisymm (hσ_np (L x) ⟨hρ_vlo.trans h1.1, h1.2.trans hx.2.le⟩) h2)
    have hR_end : R x = 1 ∨ σ (R x) = 0 := by
      rcases hR_in with h1 | ⟨h1, h2⟩
      · exact Or.inl (mem_singleton_iff.mp h1)
      · exact Or.inr (le_antisymm (hσ_np (R x) ⟨hρ_vlo.trans (hx.1.le.trans h1.1), h1.2⟩) h2)
    -- By Lemma R5.2, `(L x, R x)` meets `(α, β)`, and by `prop2_pool_zero_set_convex` it cannot lie inside `[α, β]`
    have hmeet := propC1_no_secondary_components M hρ0 hvlo_α hαβ hβ1 hSR hL_ge (hL_lt.trans hR_gt)
      hR_le hneg_LR hL_end hR_end
    have hcontains : α ∈ Ioo (L x) (R x) ∨ β ∈ Ioo (L x) (R x) := by
      by_contra hneither; push Not at hneither
      have hα_le_L : α ≤ L x := by
        by_contra hlt; push Not at hlt; exact hneither.1 ⟨hlt, hmeet.1⟩
      have hR_le_β : R x ≤ β := by
        by_contra hgt; push Not at hgt; exact hneither.2 ⟨hmeet.2, hgt⟩
      have hσL : σ (L x) = 0 := hL_end.resolve_left (by linarith)
      have hσR : σ (R x) = 0 := hR_end.resolve_left (by linarith)
      have h0 := prop2_pool_zero_set_convex M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
        (hu0_eq ▸ hL_ge) hα_le_L hL_lt hR_gt hR_le_β
        (fun t ht => hσ_np t ⟨hρ_vlo.trans (hL_ge.trans ht.1), ht.2.trans hR_le⟩) hσL hσR
      linarith
    exact ⟨hL_ge, hL_lt, hR_gt, hR_le, hneg_LR, hL_end, hR_end, hcontains⟩
  -- Key unified contradiction for `v₁ = v_lo` when `M.A v_lo < F₁ α` and `F₁` is constant on `[v_lo, α]`!
  -- Handles BOTH `ρ < M.a` (directly via `σ(a) = (a - ρ)(F₁(a)^{n-1} - F_riv(a)^{n-1}) > 0`)
  -- and `M.a ≤ ρ` (via `σ(ρ) = 0` and `σ'(ρ+) > 0`)!
  have hcontra_vlo : (∀ u ∈ Icc v_lo α, effDist M θ 0 u = effDist M θ 0 α) →
      M.A v_lo < effDist M θ 0 α → False := by
    intro hF1_lo hF1_gt
    have hF1_vlo : effDist M θ 0 v_lo = effDist M θ 0 α := hF1_lo v_lo (left_mem_Icc.mpr hvlo_α.le)
    have hFriv_lt : effDist M θ (rivalIdx M) v_lo < effDist M θ 0 α := by
      rw [hsym v_lo ⟨hρ_vlo, (hvlo_α.trans (hαβ.trans hβ1)).le⟩]
      unfold FrivOf; rw [hF1_vlo]
      unfold Market.A at hF1_gt
      have hm1 := M.m_sub_one_pos_real; have hm := M.m_pos_real
      have hF1_gt' : (M.m : ℝ) - (1 - M.F v_lo) < (M.m : ℝ) * effDist M θ 0 α := by
        have h1 : 1 - effDist M θ 0 α < (1 - M.F v_lo) / (M.m : ℝ) := by linarith
        have h2 := (lt_div_iff₀ hm).mp h1
        linarith
      have hdiv : 1 - effDist M θ 0 α < (effDist M θ 0 α - M.F v_lo) / ((M.m : ℝ) - 1) :=
        (lt_div_iff₀ hm1).mpr (by linarith)
      linarith
    by_cases hρa : ρ < M.a
    · -- Case `ρ < M.a`: `v_lo = M.a`, `F₁` and `F_riv` are constant on `[ρ, M.a]`, so `σ(M.a) > 0`!
      have hvlo_eq_a : v_lo = M.a := max_eq_right hρa.le
      have hsub := sigma_sub M m1 ρ hρ0 hρ1 hSR hρ0 hρ1 M.ha0 M.ha1.le
      rw [show sigma M m1 ρ hρ0 hρ1 θ ρ = 0 from hσ_ρ, sub_zero] at hsub
      have hc : ∫ t in ρ..M.a, (alloc M m1 (effDist M θ 0) t -
          alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
          (M.a - ρ) * ((effDist M θ 0 α) ^ (M.n - 1) - (effDist M θ (rivalIdx M) v_lo) ^ (M.n - 1)) := by
        have heq : ∫ t in ρ..M.a, (alloc M m1 (effDist M θ 0) t -
            alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
            ∫ _ in ρ..M.a, ((effDist M θ 0 α) ^ (M.n - 1) - (effDist M θ (rivalIdx M) v_lo) ^ (M.n - 1)) := by
          apply intervalIntegral.integral_congr_ae
          filter_upwards with t ht; rw [uIoc_of_le hρa.le] at ht
          rw [alloc_off_pools M m1 _ ht.1.le (fun I hI => by
            simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
            intro h; linarith [h.1, hvlo_α, hvlo_eq_a, ht.2]),
            effDist_const_below_a θ 0 ht.2, ← hvlo_eq_a, hF1_vlo,
            alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr ht.1.le)),
            effDist_const_below_a θ (rivalIdx M) ht.2, ← hvlo_eq_a]
        rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      have hpow_pos : 0 < (effDist M θ 0 α) ^ (M.n - 1) - (effDist M θ (rivalIdx M) v_lo) ^ (M.n - 1) :=
        sub_pos.mpr (pow_lt_pow_left₀ hFriv_lt (effDist_nonneg θ _ (hvlo_eq_a ▸ M.ha1.le)) (by have := M.hn; omega))
      have hσa_pos : 0 < σ M.a := by dsimp only [σ]; nlinarith [sub_pos.mpr hρa]
      linarith [hσ_np M.a ⟨hρa.le, M.ha1.le⟩]
    · -- Case `M.a ≤ ρ`: `v_lo = ρ`, `σ(ρ) = 0`, and continuity of `F_riv` at `ρ` gives `σ(u) > 0` for `u` just above `ρ`!
      push Not at hρa
      have hvlo_eq_ρ : v_lo = ρ := max_eq_left hρa
      have hcont_at : ContinuousWithinAt (effDist M θ (rivalIdx M)) (Icc v_lo α) v_lo :=
        ((effDist_continuousOn θ (rivalIdx M)).mono (fun t (ht : t ∈ Icc v_lo α) => ht.2.trans (hαβ.trans hβ1).le))
          v_lo (left_mem_Icc.mpr hvlo_α.le)
      set mid := (effDist M θ (rivalIdx M) v_lo + effDist M θ 0 α) / 2
      have hmid_gt : effDist M θ (rivalIdx M) v_lo < mid := by dsimp [mid]; linarith
      have hmid_lt : mid < effDist M θ 0 α := by dsimp [mid]; linarith
      have hev := hcont_at.preimage_mem_nhdsWithin (Iio_mem_nhds hmid_gt)
      rw [Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      let u := min α (v_lo + δ / 2)
      have hvlo_lt_u : v_lo < u := lt_min hvlo_α (by linarith)
      have hu_le_α : u ≤ α := min_le_left _ _
      have hu_1 : u ≤ 1 := hu_le_α.trans (hαβ.trans hβ1).le
      have hsub := sigma_sub M m1 ρ hρ0 hρ1 hSR hρ0 hρ1 (hρ0.trans (hvlo_eq_ρ ▸ hvlo_lt_u.le)) hu_1
      rw [show sigma M m1 ρ hρ0 hρ1 θ ρ = 0 from hσ_ρ, sub_zero] at hsub
      have hsub' : σ u = ∫ t in v_lo..u, (alloc M m1 (effDist M θ 0) t -
          alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) := by
        rw [hvlo_eq_ρ]; exact hsub
      have hc : ∫ t in v_lo..u, (alloc M m1 (effDist M θ 0) t -
          alloc M (SPA ρ hρ0 hρ1) (effDist M θ (rivalIdx M)) t) =
          ∫ t in v_lo..u, ((effDist M θ 0 α) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
        apply intervalIntegral.integral_congr_ae
        have hne : ∀ᵐ t ∂volume, t ≠ α := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with t htα ht; rw [uIoc_of_le hvlo_lt_u.le] at ht
        rw [alloc_off_pools M m1 _ (hρ_vlo.trans ht.1.le) (fun I hI => by
          simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI
          intro h; linarith [h.1, lt_of_le_of_ne (ht.2.trans hu_le_α) htα]),
          hF1_lo t ⟨ht.1.le, ht.2.trans hu_le_α⟩,
          alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρ_vlo.trans ht.1.le)))]
      have hgap_pos : 0 < (effDist M θ 0 α) ^ (M.n - 1) - mid ^ (M.n - 1) :=
        sub_pos.mpr (pow_lt_pow_left₀ hmid_lt (by linarith [effDist_nonneg θ (rivalIdx M) (hvlo_eq_ρ ▸ hρ1)])
          (by have := M.hn; omega))
      have hint_ge : ((effDist M θ 0 α) ^ (M.n - 1) - mid ^ (M.n - 1)) * (u - v_lo) ≤
          ∫ t in v_lo..u, ((effDist M θ 0 α) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
        have h1 : ∫ _ in v_lo..u, ((effDist M θ 0 α) ^ (M.n - 1) - mid ^ (M.n - 1)) ≤
            ∫ t in v_lo..u, ((effDist M θ 0 α) ^ (M.n - 1) - (effDist M θ (rivalIdx M) t) ^ (M.n - 1)) := by
          apply intervalIntegral.integral_mono_on hvlo_lt_u.le intervalIntegrable_const
            ((continuousOn_const.sub (((effDist_continuousOn θ (rivalIdx M)).mono
              (fun t (ht : t ∈ Icc v_lo u) => ht.2.trans hu_1)).pow _)).intervalIntegrable_of_Icc hvlo_lt_u.le)
          intro t ht
          have hFr_lt : effDist M θ (rivalIdx M) t < mid := hδ ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, min_le_right α (v_lo + δ / 2)], ⟨ht.1, ht.2.trans hu_le_α⟩⟩
          dsimp only [Pi.sub_apply, Pi.pow_apply]
          linarith [pow_le_pow_left₀ (effDist_nonneg θ _ (ht.2.trans hu_1)) hFr_lt.le (M.n - 1)]
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1
        exact h1
      have hσu_pos : 0 < σ u := by dsimp only [σ]; nlinarith [sub_pos.mpr hvlo_lt_u]
      linarith [hσ_np u ⟨hρ_vlo.trans hvlo_lt_u.le, hu_1⟩]
  -- Step 1: Prove `σ α < 0` and `σ β < 0`!
  have hσ_α_neg : σ α < 0 := by
    refine lt_of_le_of_ne (hσ_np α ⟨hρα, (hαβ.trans hβ1).le⟩) ?_
    intro hσα0
    -- Every `x ∈ Ioo v_lo α` has `σ x = 0` (else its component contains `α` or `β`, contradicting `σ α = 0` or `x < α < β`)
    have hσ_lo_0 : ∀ x ∈ Icc v_lo α, σ x = 0 := by
      intro x hx
      by_cases hx_end : x = v_lo ∨ x = α
      · rcases hx_end with rfl | rfl
        · have hcl : v_lo ∈ closure (Ioo v_lo α) := by rw [closure_Ioo hvlo_α.ne]; exact left_mem_Icc.mpr hvlo_α.le
          have : (𝓝[Ioo v_lo α] v_lo).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
          have h0_oo : ∀ t ∈ Ioo v_lo α, σ t = 0 := fun t ht => le_antisymm
            (hσ_np t ⟨hρ_vlo.trans ht.1.le, (ht.2.trans (hαβ.trans hβ1)).le⟩) (by
              by_contra hlt; push Not at hlt
              have hc := hcomp t ⟨ht.1, ht.2.trans (hαβ.trans hβ1)⟩ hlt
              rcases hc.2.2.2.2.2.2.2 with hαin | hβin
              · linarith [hc.2.2.2.2.1 α hαin]
              · have hαin : α ∈ Ioo (L t) (R t) := ⟨hc.2.1.trans ht.2, hαβ.trans hβin.2⟩
                linarith [hc.2.2.2.2.1 α hαin])
          exact tendsto_nhds_unique ((hσ_cont v_lo (left_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
            (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo v_lo α) => ⟨ht.1.le, (ht.2.trans (hαβ.trans hβ1)).le⟩)))
            (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
        · exact hσα0
      · push Not at hx_end
        have hx_oo : x ∈ Ioo v_lo α := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx_end.1), lt_of_le_of_ne hx.2 hx_end.2⟩
        refine le_antisymm (hσ_np x ⟨hρ_vlo.trans hx.1, hx.2.trans (hαβ.trans hβ1).le⟩) ?_
        by_contra hlt; push Not at hlt
        have hc := hcomp x ⟨hx_oo.1, hx_oo.2.trans (hαβ.trans hβ1)⟩ hlt
        rcases hc.2.2.2.2.2.2.2 with hαin | hβin
        · linarith [hc.2.2.2.2.1 α hαin]
        · have hαin : α ∈ Ioo (L x) (R x) := ⟨hc.2.1.trans hx_oo.2, hαβ.trans hβin.2⟩
          linarith [hc.2.2.2.2.1 α hαin]
    have hF1_α : effDist M θ 0 α = M.A α :=
      (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ le_rfl) hvlo_α (hαβ.trans hβ1).le
        (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.1, hu.2])
        hσ_lo_0).1 α (right_mem_Icc.mpr hvlo_α.le)
    have hFriv_α : effDist M θ (rivalIdx M) α = M.A α := by
      rw [hsym α ⟨hρα, (hαβ.trans hβ1).le⟩]; unfold FrivOf; rw [hF1_α]; unfold Market.A
      have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
    by_cases hσβ : σ β = 0
    · -- Then `σ = 0` on ALL of `[α, β]` (by `prop2_pool_zero_set_convex`) and on `[β, 1]`!
      have hσ_mid : ∀ u ∈ Icc α β, σ u = 0 := fun u hu => by
        rcases eq_or_lt_of_le hu.1 with rfl | h1
        · exact hσα0
        · rcases eq_or_lt_of_le hu.2 with rfl | h2
          · exact hσβ
          · exact prop2_pool_zero_set_convex M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
              (hu0_eq ▸ hvlo_α.le) le_rfl h1 h2 le_rfl
              (fun t ht => hσ_np t ⟨hρα.trans ht.1, ht.2.trans hβ1.le⟩) hσα0 hσβ
      have hFriv_const := (prop2_sigma_zero_in_pool M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
        (hu0_eq ▸ hvlo_α.le) le_rfl hαβ le_rfl hσ_mid).1
      have hσ_hi : ∀ u ∈ Icc β 1, σ u = 0 := by
        intro u hu
        have h0_oo : ∀ t ∈ Ioo β 1, σ t = 0 := fun t ht => le_antisymm
          (hσ_np t ⟨hρα.trans (hαβ.le.trans ht.1.le), ht.2.le⟩) (by
            by_contra hlt; push Not at hlt
            have hc := hcomp t ⟨hvlo_α.trans (hαβ.trans ht.1), ht.2⟩ hlt
            rcases hc.2.2.2.2.2.2.2 with hαin | hβin
            · have hβin : β ∈ Ioo (L t) (R t) := ⟨hαin.1.trans hαβ, ht.1.trans hc.2.2.1⟩
              linarith [hc.2.2.2.2.1 β hβin]
            · linarith [hc.2.2.2.2.1 β hβin])
        rcases eq_or_lt_of_le hu.1 with rfl | h1
        · exact hσβ
        · rcases eq_or_lt_of_le hu.2 with rfl | h2
          · have hcl : (1 : ℝ) ∈ closure (Ioo β 1) := by rw [closure_Ioo hβ1.ne]; exact right_mem_Icc.mpr hβ1.le
            have : (𝓝[Ioo β 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
            exact tendsto_nhds_unique ((hσ_cont 1 (right_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
              (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo β 1) => ⟨(hvlo_α.trans (hαβ.trans ht.1)).le, ht.2.le⟩)))
              (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
          · exact h0_oo u ⟨h1, h2⟩
      have hF1_β : effDist M θ 0 β = M.A β :=
        (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ (hvlo_α.trans hαβ).le) hβ1 le_rfl
          (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.2, hu.1])
          hσ_hi).1 β (left_mem_Icc.mpr hβ1.le)
      have hFriv_β : effDist M θ (rivalIdx M) β = M.A β := by
        rw [hsym β ⟨hρα.trans hαβ.le, hβ1.le⟩]; unfold FrivOf; rw [hF1_β]; unfold Market.A
        have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
      have heq_pow : (M.A α) ^ (M.n - 1) = (M.A β) ^ (M.n - 1) := by
        have h1 := hFriv_const α (left_mem_Icc.mpr hαβ.le)
        have h2 := hFriv_const β (right_mem_Icc.mpr hαβ.le)
        rw [hFriv_α] at h1; rw [hFriv_β] at h2; linarith
      have hAlt := M.A_strictMonoOn ⟨ha_vlo.trans hvlo_α.le, (hαβ.trans hβ1).le⟩
        ⟨ha_vlo.trans (hvlo_α.le.trans hαβ.le), hβ1.le⟩ hαβ
      have hpow_lt := pow_lt_pow_left₀ (n := M.n - 1) hAlt (M.A_pos (hαβ.trans hβ1).le).le (by have := M.hn; omega)
      linarith
    · -- `σ β < 0`, so let `(y₁, y₂) = (L β, R β)` with `α ≤ y₁ < β < y₂ ≤ 1`
      have hσβ_neg : σ β < 0 := lt_of_le_of_ne (hσ_np β ⟨hρα.trans hαβ.le, hβ1.le⟩) hσβ
      have hc := hcomp β ⟨hvlo_α.trans hαβ, hβ1⟩ hσβ_neg
      have hα_le_L : α ≤ L β := by
        by_contra hlt; push Not at hlt
        linarith [hc.2.2.2.2.1 α ⟨hlt, hαβ.trans hc.2.2.1⟩]
      have hF1_y2 : effDist M θ 0 (R β) = M.A α := by
        have hconst := (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hc.2.1.trans hc.2.2.1).le hc.2.2.2.1
          hc.2.2.2.2.1).2 (L β) (left_mem_Icc.mpr (hc.2.1.trans hc.2.2.1).le) (R β) (right_mem_Icc.mpr (hc.2.1.trans hc.2.2.1).le)
        rcases eq_or_lt_of_le hα_le_L with hαL | hα_lt_L
        · rw [← hαL] at hconst; linarith
        · have hσ_αL : ∀ u ∈ Icc α (L β), σ u = 0 := fun u hu => by
            rcases eq_or_lt_of_le hu.1 with rfl | h1
            · exact hσα0
            · rcases eq_or_lt_of_le hu.2 with rfl | h2
              · exact hc.2.2.2.2.2.1.resolve_left (by linarith)
              · exact prop2_pool_zero_set_convex M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
                  (hu0_eq ▸ hvlo_α.le) le_rfl h1 h2 hc.2.1.le
                  (fun t ht => hσ_np t ⟨hρα.trans ht.1, ht.2.trans (hc.2.1.le.trans hβ1.le)⟩)
                  hσα0 (hc.2.2.2.2.2.1.resolve_left (by linarith))
          have hpool_eq := (prop2_sigma_zero_in_pool M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
            (hu0_eq ▸ hvlo_α.le) le_rfl hα_lt_L hc.2.1.le hσ_αL).1 α (left_mem_Icc.mpr hα_lt_L.le)
          rw [hFriv_α, ← hF1_α] at hpool_eq
          have hF1_αβ_eq : effDist M θ 0 α = effDist M θ 0 β := by
            by_contra hne
            have hlt : effDist M θ 0 α < effDist M θ 0 β :=
              lt_of_le_of_ne (vs_effDist_monotoneOn θ 0 (hαβ.trans hβ1).le hβ1.le hαβ.le) hne
            linarith [(vs_poolAvg_strict_bounds M.hn (effDist_nonneg θ 0 (hαβ.trans hβ1).le) hlt).1]
          have hconst_β := (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hc.2.1.trans hc.2.2.1).le hc.2.2.2.1
            hc.2.2.2.2.1).2 β ⟨hc.2.1.le, hc.2.2.1.le⟩ (R β) (right_mem_Icc.mpr (hc.2.1.trans hc.2.2.1).le)
          linarith
      rcases eq_or_lt_of_le hc.2.2.2.1 with hR1 | hR_lt1
      · rw [hR1, vs_effDist_one] at hF1_y2
        have hAlt1 : M.A α < 1 := by
          rw [← M.A_one]; exact M.A_strictMonoOn ⟨ha_vlo.trans hvlo_α.le, (hαβ.trans hβ1).le⟩ (right_mem_Icc.mpr M.ha1.le) (hαβ.trans hβ1)
        linarith
      · have hσ_hi : ∀ u ∈ Icc (R β) 1, σ u = 0 := by
          intro u hu
          have h0_oo : ∀ t ∈ Ioo (R β) 1, σ t = 0 := fun t ht => le_antisymm
            (hσ_np t ⟨hρα.trans (hαβ.le.trans (hc.2.2.1.le.trans ht.1.le)), ht.2.le⟩) (by
              by_contra hlt; push Not at hlt
              have hc' := hcomp t ⟨hvlo_α.trans (hαβ.trans (hc.2.2.1.trans ht.1)), ht.2⟩ hlt
              have hR_le_Lt : R β ≤ L t := by
                by_contra hlt'; push Not at hlt'
                linarith [hc'.2.2.2.2.1 (R β) ⟨hlt', ht.1.trans hc'.2.2.1⟩, hc.2.2.2.2.2.2.1.resolve_left hR_lt1.ne]
              rcases hc'.2.2.2.2.2.2.2 with hαin | hβin
              · linarith [hαin.1, hc.2.2.1, hαβ]
              · linarith [hβin.1, hc.2.2.1, hαβ])
          rcases eq_or_lt_of_le hu.1 with rfl | h1
          · exact hc.2.2.2.2.2.2.1.resolve_left hR_lt1.ne
          · rcases eq_or_lt_of_le hu.2 with rfl | h2
            · have hcl : (1 : ℝ) ∈ closure (Ioo (R β) 1) := by rw [closure_Ioo hR_lt1.ne]; exact right_mem_Icc.mpr hR_lt1.le
              have : (𝓝[Ioo (R β) 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
              exact tendsto_nhds_unique ((hσ_cont 1 (right_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
                (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo (R β) 1) => ⟨(hvlo_α.trans (hαβ.trans (hc.2.2.1.trans ht.1))).le, ht.2.le⟩)))
                (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
            · exact h0_oo u ⟨h1, h2⟩
        have hF1_R : effDist M θ 0 (R β) = M.A (R β) :=
          (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ (hvlo_α.trans (hαβ.trans hc.2.2.1)).le) hR_lt1 le_rfl
            (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.2, hc.2.2.1, hu.1])
            hσ_hi).1 (R β) (left_mem_Icc.mpr hR_lt1.le)
        have hAlt := M.A_strictMonoOn ⟨ha_vlo.trans hvlo_α.le, (hαβ.trans hβ1).le⟩
          ⟨ha_vlo.trans (hvlo_α.trans (hαβ.trans hc.2.2.1)).le, hR_lt1.le⟩ (hαβ.trans hc.2.2.1)
        linarith
  have hσ_β_neg : σ β < 0 := by
    refine lt_of_le_of_ne (hσ_np β ⟨hρα.trans hαβ.le, hβ1.le⟩) ?_
    intro hσβ0
    have hσ_hi_0 : ∀ x ∈ Icc β 1, σ x = 0 := by
      intro x hx
      have h0_oo : ∀ t ∈ Ioo β 1, σ t = 0 := fun t ht => le_antisymm
        (hσ_np t ⟨hρα.trans (hαβ.le.trans ht.1.le), ht.2.le⟩) (by
          by_contra hlt; push Not at hlt
          have hc := hcomp t ⟨hvlo_α.trans (hαβ.trans ht.1), ht.2⟩ hlt
          rcases hc.2.2.2.2.2.2.2 with hαin | hβin
          · linarith [hc.2.2.2.2.1 β ⟨hαin.1.trans hαβ, ht.1.trans hc.2.2.1⟩]
          · linarith [hc.2.2.2.2.1 β hβin])
      rcases eq_or_lt_of_le hx.1 with rfl | h1
      · exact hσβ0
      · rcases eq_or_lt_of_le hx.2 with rfl | h2
        · have hcl : (1 : ℝ) ∈ closure (Ioo β 1) := by rw [closure_Ioo hβ1.ne]; exact right_mem_Icc.mpr hβ1.le
          have : (𝓝[Ioo β 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
          exact tendsto_nhds_unique ((hσ_cont 1 (right_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
            (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo β 1) => ⟨(hvlo_α.trans (hαβ.trans ht.1)).le, ht.2.le⟩)))
            (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
        · exact h0_oo x ⟨h1, h2⟩
    have hF1_β : effDist M θ 0 β = M.A β :=
      (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ (hvlo_α.trans hαβ).le) hβ1 le_rfl
        (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.2, hu.1])
        hσ_hi_0).1 β (left_mem_Icc.mpr hβ1.le)
    have hFriv_β : effDist M θ (rivalIdx M) β = M.A β := by
      rw [hsym β ⟨hρα.trans hαβ.le, hβ1.le⟩]; unfold FrivOf; rw [hF1_β]; unfold Market.A
      have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
    have hc := hcomp α ⟨hvlo_α, hαβ.trans hβ1⟩ hσ_α_neg
    have hR_le_β : R α ≤ β := by
      by_contra hgt; push Not at hgt; linarith [hc.2.2.2.2.1 β ⟨hc.2.1.trans hαβ, hgt⟩]
    have hF1_α_eq : effDist M θ 0 α = M.A β := by
      rcases eq_or_lt_of_le hR_le_β with hRβ | hR_lt_β
      · have hconst := (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hc.2.1.trans hc.2.2.1).le hc.2.2.2.1
          hc.2.2.2.2.1).2 α ⟨hc.2.1.le, hc.2.2.1.le⟩ (R α) (right_mem_Icc.mpr (hc.2.1.trans hc.2.2.1).le)
        rw [hRβ, hF1_β] at hconst; exact hconst
      · have hσ_Rβ : ∀ u ∈ Icc (R α) β, σ u = 0 := fun u hu => by
          rcases eq_or_lt_of_le hu.1 with rfl | h1
          · exact hc.2.2.2.2.2.2.1.resolve_left (by linarith)
          · rcases eq_or_lt_of_le hu.2 with rfl | h2
            · exact hσβ0
            · exact prop2_pool_zero_set_convex M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
                (hu0_eq ▸ (hvlo_α.trans hc.2.2.1).le) hc.2.2.1.le h1 h2 le_rfl
                (fun t ht => hσ_np t ⟨hρα.trans (hc.2.2.1.le.trans ht.1), ht.2.trans hβ1.le⟩)
                (hc.2.2.2.2.2.2.1.resolve_left (by linarith)) hσβ0
        have hpool_eq := (prop2_sigma_zero_in_pool M m1 ρ hρ0 hρ1 hSR (I := ⟨α, β, hαβ⟩) (by simp [m1, singlePoolMech])
          (hu0_eq ▸ (hvlo_α.trans hc.2.2.1).le) hc.2.2.1.le hR_lt_β le_rfl hσ_Rβ).1 β (right_mem_Icc.mpr hR_lt_β.le)
        rw [hFriv_β, ← hF1_β] at hpool_eq
        by_contra hne
        have hlt : effDist M θ 0 α < effDist M θ 0 β :=
          lt_of_le_of_ne (vs_effDist_monotoneOn θ 0 (hαβ.trans hβ1).le hβ1.le hαβ.le) (by rw [hF1_β]; exact hne)
        linarith [(vs_poolAvg_strict_bounds M.hn (effDist_nonneg θ 0 (hαβ.trans hβ1).le) hlt).2]
    rcases eq_or_lt_of_le hc.1 with hL_eq | hL_gt
    · have hF1_lo : ∀ u ∈ Icc v_lo α, effDist M θ 0 u = effDist M θ 0 α := fun u hu =>
        (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hc.2.1.trans hc.2.2.1).le hc.2.2.2.1
          hc.2.2.2.2.1).2 u ⟨hL_eq.ge.trans hu.1, hu.2.trans hc.2.2.1.le⟩ α ⟨hc.2.1.le, hc.2.2.1.le⟩
      have hAlt := M.A_strictMonoOn ⟨ha_vlo, (hvlo_α.trans (hαβ.trans hβ1)).le⟩
        ⟨ha_vlo.trans (hvlo_α.trans hαβ).le, hβ1.le⟩ (hvlo_α.trans hαβ)
      exact hcontra_vlo hF1_lo (by linarith)
    · have hσ_lo : ∀ u ∈ Icc v_lo (L α), σ u = 0 := by
        intro u hu
        have h0_oo : ∀ t ∈ Ioo v_lo (L α), σ t = 0 := fun t ht => le_antisymm
          (hσ_np t ⟨hρ_vlo.trans ht.1.le, (ht.2.trans (hc.2.1.trans (hαβ.trans hβ1))).le⟩) (by
            by_contra hlt; push Not at hlt
            have hc' := hcomp t ⟨ht.1, ht.2.trans (hc.2.1.trans (hαβ.trans hβ1))⟩ hlt
            have hRt_le_L : R t ≤ L α := by
              by_contra hgt; push Not at hgt
              linarith [hc'.2.2.2.2.1 (L α) ⟨hc'.2.1.trans ht.2, hgt⟩, hc.2.2.2.2.2.1.resolve_left hL_gt.ne']
            rcases hc'.2.2.2.2.2.2.2 with hαin | hβin
            · linarith [hαin.2, hc.2.1, hαβ]
            · linarith [hβin.2, hc.2.1, hαβ])
        rcases eq_or_lt_of_le hu.2 with rfl | h2
        · exact hc.2.2.2.2.2.1.resolve_left hL_gt.ne'
        · rcases eq_or_lt_of_le hu.1 with rfl | h1
          · have hcl : v_lo ∈ closure (Ioo v_lo (L α)) := by rw [closure_Ioo hL_gt.ne]; exact left_mem_Icc.mpr hL_gt.le
            have : (𝓝[Ioo v_lo (L α)] v_lo).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
            exact tendsto_nhds_unique ((hσ_cont v_lo (left_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
              (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo v_lo (L α)) => ⟨ht.1.le, (ht.2.trans (hc.2.1.trans (hαβ.trans hβ1))).le⟩)))
              (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
          · exact h0_oo u ⟨h1, h2⟩
      have hF1_L : effDist M θ 0 (L α) = M.A (L α) :=
        (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ le_rfl) hL_gt (hc.2.1.trans (hαβ.trans hβ1)).le
          (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.1, hc.2.1, hu.2])
          hσ_lo).1 (L α) (right_mem_Icc.mpr hL_gt.le)
      have hconst := (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hc.2.1.trans hc.2.2.1).le hc.2.2.2.1
        hc.2.2.2.2.1).2 (L α) (left_mem_Icc.mpr (hc.2.1.trans hc.2.2.1).le) α ⟨hc.2.1.le, hc.2.2.1.le⟩
      have hAlt := M.A_strictMonoOn ⟨ha_vlo.trans hL_gt.le, (hc.2.1.trans (hαβ.trans hβ1)).le⟩
        ⟨ha_vlo.trans (hvlo_α.trans hαβ).le, hβ1.le⟩ (hc.2.1.trans hαβ)
      linarith
  -- Step 2: Set `v₁ := L α` and `v₄ := R β`, and verify `v_lo < v₁ < α < β < v₄ < 1`!
  have hcα := hcomp α ⟨hvlo_α, hαβ.trans hβ1⟩ hσ_α_neg
  have hcβ := hcomp β ⟨hvlo_α.trans hαβ, hβ1⟩ hσ_β_neg
  set v₁ := L α
  set v₄ := R β
  have hv1_lo : v_lo ≤ v₁ := hcα.1
  have hv1_α : v₁ < α := hcα.2.1
  have hβ_v4 : β < v₄ := hcβ.2.2.1
  have hv4_1 : v₄ ≤ 1 := hcβ.2.2.2.1
  have hv14 : v₁ < v₄ := hv1_α.trans (hαβ.trans hβ_v4)
  have hF1_const_lo : ∀ u ∈ Icc v₁ α, effDist M θ 0 u = effDist M θ 0 α := fun u hu =>
    (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hcα.2.1.trans hcα.2.2.1).le hcα.2.2.2.1
      hcα.2.2.2.2.1).2 u ⟨hu.1, hu.2.trans hcα.2.2.1.le⟩ α ⟨hcα.2.1.le, hcα.2.2.1.le⟩
  have hF1_const_hi : ∀ u ∈ Icc β v₄, effDist M θ 0 u = effDist M θ 0 β := fun u hu =>
    (prop2_sigma_neg_on_Ioo M m1 ρ hρ0 hρ1 hSR (hcβ.2.1.trans hcβ.2.2.1).le hcβ.2.2.2.1
      hcβ.2.2.2.2.1).2 u ⟨hcβ.2.1.le.trans hu.1, hu.2⟩ β ⟨hcβ.2.1.le, hcβ.2.2.1.le⟩
  have hF1_step : effDist M θ 0 β - effDist M θ 0 α ≤ η_p :=
    (effDist_le_F_diff θ 0 hαβ.le hβ1.le).2
  have hF1_unif_lo : v_lo < v₁ → ∀ u ∈ Icc v_lo v₁, effDist M θ 0 u = M.A u := by
    intro hlt
    have hσ_lo : ∀ u ∈ Icc v_lo v₁, σ u = 0 := by
      intro u hu
      have h0_oo : ∀ t ∈ Ioo v_lo v₁, σ t = 0 := fun t ht => le_antisymm
        (hσ_np t ⟨hρ_vlo.trans ht.1.le, (ht.2.trans (hv1_α.trans (hαβ.trans hβ1))).le⟩) (by
          by_contra hlt'; push Not at hlt'
          have hc' := hcomp t ⟨ht.1, ht.2.trans (hv1_α.trans (hαβ.trans hβ1))⟩ hlt'
          have hRt_le : R t ≤ v₁ := by
            by_contra hgt; push Not at hgt
            linarith [hc'.2.2.2.2.1 v₁ ⟨hc'.2.1.trans ht.2, hgt⟩, hcα.2.2.2.2.2.1.resolve_left hlt.ne']
          rcases hc'.2.2.2.2.2.2.2 with hαin | hβin
          · linarith [hαin.2, hv1_α, hαβ]
          · linarith [hβin.2, hv1_α, hαβ])
      rcases eq_or_lt_of_le hu.2 with rfl | h2
      · exact hcα.2.2.2.2.2.1.resolve_left hlt.ne'
      · rcases eq_or_lt_of_le hu.1 with rfl | h1
        · have hcl : v_lo ∈ closure (Ioo v_lo v₁) := by rw [closure_Ioo hlt.ne]; exact left_mem_Icc.mpr hlt.le
          have : (𝓝[Ioo v_lo v₁] v_lo).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
          exact tendsto_nhds_unique ((hσ_cont v_lo (left_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
            (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo v_lo v₁) => ⟨ht.1.le, (ht.2.trans (hv1_α.trans (hαβ.trans hβ1))).le⟩)))
            (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
        · exact h0_oo u ⟨h1, h2⟩
    exact (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ le_rfl) hlt (hv1_α.trans (hαβ.trans hβ1)).le
      (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.1, hv1_α, hu.2])
      hσ_lo).1
  have hF1_unif_hi : v₄ < 1 → ∀ u ∈ Icc v₄ 1, effDist M θ 0 u = M.A u := by
    intro hlt
    have hσ_hi : ∀ u ∈ Icc v₄ 1, σ u = 0 := by
      intro u hu
      have h0_oo : ∀ t ∈ Ioo v₄ 1, σ t = 0 := fun t ht => le_antisymm
        (hσ_np t ⟨hρα.trans (hαβ.le.trans (hβ_v4.le.trans ht.1.le)), ht.2.le⟩) (by
          by_contra hlt'; push Not at hlt'
          have hc' := hcomp t ⟨hvlo_α.trans (hαβ.trans (hβ_v4.trans ht.1)), ht.2⟩ hlt'
          have hv4_le : v₄ ≤ L t := by
            by_contra hlt''; push Not at hlt''
            linarith [hc'.2.2.2.2.1 v₄ ⟨hlt'', ht.1.trans hc'.2.2.1⟩, hcβ.2.2.2.2.2.2.1.resolve_left hlt.ne]
          rcases hc'.2.2.2.2.2.2.2 with hαin | hβin
          · linarith [hαin.1, hβ_v4, hαβ]
          · linarith [hβin.1, hβ_v4, hαβ])
      rcases eq_or_lt_of_le hu.1 with rfl | h1
      · exact hcβ.2.2.2.2.2.2.1.resolve_left hlt.ne
      · rcases eq_or_lt_of_le hu.2 with rfl | h2
        · have hcl : (1 : ℝ) ∈ closure (Ioo v₄ 1) := by rw [closure_Ioo hlt.ne]; exact right_mem_Icc.mpr hlt.le
          have : (𝓝[Ioo v₄ 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
          exact tendsto_nhds_unique ((hσ_cont 1 (right_mem_Icc.mpr (hvlo_α.trans (hαβ.trans hβ1)).le)).mono_left
            (nhdsWithin_mono _ (fun t (ht : t ∈ Ioo v₄ 1) => ⟨(hvlo_α.trans (hαβ.trans (hβ_v4.trans ht.1))).le, ht.2.le⟩)))
            (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h0_oo t ht).symm))
        · exact h0_oo u ⟨h1, h2⟩
    exact (prop2_sigma_zero_off_pools M m1 ρ hρ0 hρ1 hSR (hu0_eq ▸ (hvlo_α.trans (hαβ.trans hβ_v4)).le) hlt le_rfl
      (fun I hI u hu => by simp only [m1, singlePoolMech, List.mem_singleton] at hI; subst hI; intro h; linarith [h.2, hβ_v4, hu.1])
      hσ_hi).1
  -- Step 3: Rule out `v₄ = 1` (without assuming `σ v₁ = 0` when `v₁ = v_lo`!)
  have hv4_lt1 : v₄ < 1 := by
    by_contra h
    have hv4_eq : v₄ = 1 := le_antisymm hv4_1 (not_lt.mp h)
    have hF1_β_eq1 : effDist M θ 0 β = 1 := by
      have := hF1_const_hi 1 ⟨hβ1.le, hv4_eq.ge⟩
      rw [vs_effDist_one] at this; exact this.symm
    have hF1_α_ge : 1 - η_p ≤ effDist M θ 0 α := by linarith
    rcases eq_or_lt_of_le hv1_lo with hv1_eq_lo | hv1_gt_lo
    · -- If `v₁ = v_lo`: `1 - η_p > M.A β > M.A v_lo`, so `hcontra_vlo` fires immediately!
      have hAβ_lt : M.A β < 1 - η_p := by unfold Market.A; linarith
      have hAlt := M.A_strictMonoOn ⟨ha_vlo, (hvlo_α.trans (hαβ.trans hβ1)).le⟩
        ⟨ha_vlo.trans (hvlo_α.trans hαβ).le, hβ1.le⟩ (hvlo_α.trans hαβ)
      exact hcontra_vlo (hv1_eq_lo ▸ hF1_const_lo) (by linarith)
    · -- If `v_lo < v₁`: `σ v₁ = 0` IS genuinely true here, so apply `propC1_narrow_pool_induces_interior_band`!
      have hσ_v1 : σ v₁ = 0 := hcα.2.2.2.2.2.1.resolve_left hv1_gt_lo.ne'
      have hprop := propC1_narrow_pool_induces_interior_band M hρ0 (hρ_vlo.trans_lt (hvlo_α.trans (hαβ.trans hβ1)))
        hvlo_α hαβ hβ1 hv1_lo hv1_α.le hβ_v4.le hv4_1 hη1 hη2
        (effDist M θ 0) (effDist M θ (rivalIdx M)) σ
        (fun x hx y hy hxy => vs_effDist_monotoneOn θ 0 (hx.2.trans hv4_1) (hy.2.trans hv4_1) hxy)
        hF1_const_lo hF1_const_hi hF1_step
        (fun _ => vs_effDist_one θ 0) (fun hlt => hF1_unif_hi hlt v₄ (left_mem_Icc.mpr hlt.le))
        (fun hlt => hF1_unif_lo hlt v₁ (right_mem_Icc.mpr hlt.le))
        (fun u hu => by
          rw [hsym u ⟨hρ_vlo.trans (hv1_lo.trans hu.1), hu.2.trans hv4_1⟩]
          unfold FrivOf Market.A
          have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring)
        ((effDist_continuousOn θ (rivalIdx M)).mono (fun u (hu : u ∈ Icc v₁ v₄) => hu.2.trans hv4_1))
        (fun u hu => hσ_np u ⟨hρ_vlo.trans (hv1_lo.trans hu.1), hu.2.trans hv4_1⟩)
        hσ_v1
        (fun u hu => by
          have hsub := sigma_sub M m1 ρ hρ0 hρ1 hSR (hρ0.trans (hρ_vlo.trans hv1_lo)) (hv14.le.trans hv4_1)
            (hρ0.trans (hρ_vlo.trans (hv1_lo.trans hu.1))) (hu.2.trans hv4_1)
          rw [hsub]; apply intervalIntegral.integral_congr
          intro t ht; dsimp only; rw [uIcc_of_le hu.1] at ht
          rw [alloc_SPA, ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρ_vlo.trans (hv1_lo.trans ht.1))))]; rfl)
      exact absurd hv4_eq hprop.2.1.ne
  -- Step 4: Rule out `v₁ = v_lo` via `hcontra_vlo`!
  have hv1_gt_lo : v_lo < v₁ := by
    by_contra h
    have hv1_eq_lo : v₁ = v_lo := le_antisymm (not_lt.mp h) hv1_lo
    have hF1_v4 : effDist M θ 0 v₄ = M.A v₄ := hF1_unif_hi hv4_lt1 v₄ (left_mem_Icc.mpr hv4_lt1.le)
    have hF1_β : effDist M θ 0 β = M.A v₄ := by
      have := hF1_const_hi v₄ (right_mem_Icc.mpr hβ_v4.le); linarith
    have hAv4_ge : M.A β ≤ M.A v₄ :=
      M.A_strictMonoOn.monotoneOn ⟨ha_vlo.trans (hvlo_α.trans hαβ).le, hβ1.le⟩
        ⟨ha_vlo.trans (hvlo_α.trans (hαβ.trans hβ_v4)).le, hv4_lt1.le⟩ hβ_v4.le
    have hAβ_gap : η_p < M.A β - M.A v_lo := by
      unfold Market.A
      have heq : (1 - (1 - M.F β) / (M.m : ℝ)) - (1 - (1 - M.F v_lo) / (M.m : ℝ)) =
          (M.F β - M.F v_lo) / (M.m : ℝ) := by ring
      rw [heq]
      have hFαβ := M.F_strictMonoOn ⟨ha_vlo.trans hvlo_α.le, (hαβ.trans hβ1).le⟩
        ⟨ha_vlo.trans (hvlo_α.trans hαβ).le, hβ1.le⟩ hαβ
      exact hη2.trans (div_lt_div_of_pos_right (by linarith) M.m_pos_real)
    exact hcontra_vlo (hv1_eq_lo ▸ hF1_const_lo) (by linarith)
  -- Step 5: Assemble `IsInteriorBand M ρ α β θ v₁ v₄` and width bound `(F(v₄) - F(v₁)) / m ≤ F(β) - F(α)`!
  have hF1_v1 : effDist M θ 0 v₁ = M.A v₁ := hF1_unif_lo hv1_gt_lo v₁ (right_mem_Icc.mpr hv1_gt_lo.le)
  have hF1_v4 : effDist M θ 0 v₄ = M.A v₄ := hF1_unif_hi hv4_lt1 v₄ (left_mem_Icc.mpr hv4_lt1.le)
  have hwidth : (M.F v₄ - M.F v₁) / (M.m : ℝ) ≤ M.F β - M.F α := by
    have hc1 := hF1_const_lo v₁ (left_mem_Icc.mpr hv1_α.le)
    have hc4 := hF1_const_hi v₄ (right_mem_Icc.mpr hβ_v4.le)
    have hAdiff : M.A v₄ - M.A v₁ = (M.F v₄ - M.F v₁) / (M.m : ℝ) := by unfold Market.A; ring
    linarith
  refine ⟨v₁, v₄, ⟨hv1_gt_lo, hv14, hv4_lt1, hv1_α.le, hβ_v4.le, ?_, ?_, ?_⟩, hwidth⟩
  · rintro u (hu | hu)
    · exact hF1_unif_lo hv1_gt_lo u hu
    · exact hF1_unif_hi hv4_lt1 u hu
  · intro ε hε
    let u := (v₁ + min (min (v₁ + ε) v₄) α) / 2
    have hmin_gt : v₁ < min (min (v₁ + ε) v₄) α := lt_min (lt_min (by linarith) hv14) hv1_α
    have hu_gt : v₁ < u := by dsimp [u]; linarith
    have hu_lt_α : u < α := by dsimp [u]; linarith [min_le_right (min (v₁ + ε) v₄) α]
    refine ⟨u, ⟨hu_gt, by dsimp [u]; linarith [min_le_left (min (v₁ + ε) v₄) α]⟩, ?_⟩
    rw [hF1_const_lo u ⟨hu_gt.le, hu_lt_α.le⟩, ← hF1_const_lo v₁ (left_mem_Icc.mpr hv1_α.le), hF1_v1]
    exact ne_of_lt (M.A_strictMonoOn ⟨ha_vlo.trans hv1_lo, (hv14.trans hv4_lt1).le⟩
      ⟨ha_vlo.trans (hv1_lo.trans hu_gt.le), (hu_lt_α.trans (hαβ.trans hβ1)).le⟩ hu_gt)
  · intro ε hε
    let u := (max (max v₁ (v₄ - ε)) β + v₄) / 2
    have hmax_lt : max (max v₁ (v₄ - ε)) β < v₄ := max_lt (max_lt hv14 (by linarith)) hβ_v4
    have hu_lt : u < v₄ := by dsimp [u]; linarith
    have hu_gt_β : β < u := by dsimp [u]; linarith [le_max_right (max v₁ (v₄ - ε)) β]
    refine ⟨u, ⟨by dsimp [u]; linarith [le_max_left (max v₁ (v₄ - ε)) β], hu_lt⟩, ?_⟩
    rw [hF1_const_hi u ⟨hu_gt_β.le, hu_lt.le⟩, ← hF1_const_hi v₄ (right_mem_Icc.mpr hβ_v4.le), hF1_v4]
    exact ne_of_gt (M.A_strictMonoOn ⟨ha_vlo.trans (hvlo_α.trans (hαβ.trans hu_gt_β)).le, hu_lt.le.trans hv4_lt1.le⟩
      ⟨ha_vlo.trans (hv1_lo.trans hv14.le), hv4_lt1.le⟩ hu_lt)

/-- **End-to-End Proposition C.1 (Small-Pool `sellerRev` Expansion from `IsSR`)**:
Under `M : SmoothMarket`, `inv : M.toMarket.InverseDemand`, `0 ≤ ρ`, and `v ∈ (max ρ a, 1)`,
for every `ε > 0` there exists `η > 0` such that for EVERY narrow pool `(α, β)` containing `v`
with `max ρ a < α < v < β < 1`, `β - α < η`, and EVERY `IsSR` continuation `θ` for
`singlePoolMech ρ α β`, there exists an interior band `[v₁, v₄]` (`IsInteriorBand`) with
`q_lo = (1 - F v₄) / m`, `q_hi = (1 - F v₁) / m`, `d = q_hi - q_lo ≤ F β - F α`, and
`| (sellerRev_dev - sellerRev_sym) - ((n(n-1)/24) * (2 ∂_{tt}Π + ∂_{tq}Π) * (1 - q_lo)^(n-2)) * d³ | ≤ ε * d³`. -/
theorem end_to_end_propC1_small_pool (M : SmoothMarket) (inv : M.toMarket.InverseDemand)
    {ρ v : ℝ} (hρ0 : 0 ≤ ρ) (hv_lo : max ρ M.a < v) (hv_hi : v < 1) :
    let q := (1 - M.F v) / (M.m : ℝ)
    let P' := invDemandDeriv M.toMarket inv
    let P'' := invDemandDeriv2 M inv
    let coeff := ((M.n : ℝ) * ((M.n : ℝ) - 1) / 24) *
      (2 * d_tt_Pi M.m P' P'' q q + d_tq_Pi M.m P' P'' q q)
    ∀ ε > 0, ∃ η > 0, ∀ (α β : ℝ) (hlo : max ρ M.a < α) (hαv : α < v) (hvβ : v < β) (hβ1 : β < 1),
      β - α < η →
      ∀ (θ : VisitStrategy M.toMarket),
        let hρα : ρ ≤ α := (le_max_left ρ M.a).trans hlo.le
        let hαβ : α < β := hαv.trans hvβ
        let hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1.le)
        IsSR M.toMarket (unilateralProfile M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) ρ hρ0 hρ1) θ →
        ∃ v₁ v₄ : ℝ,
          IsInteriorBand M.toMarket ρ α β θ v₁ v₄ ∧
          (M.F v₄ - M.F v₁) / (M.m : ℝ) ≤ M.F β - M.F α ∧
          let q_lo := (1 - M.F v₄) / (M.m : ℝ)
          let q_hi := (1 - M.F v₁) / (M.m : ℝ)
          |(sellerRev M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) θ 0 -
              sellerRev M.toMarket (SPA ρ hρ0 hρ1) (uniformVisit M.toMarket) 0) -
            coeff * (1 - q_lo) ^ (M.n - 2) * (q_hi - q_lo) ^ 3| ≤ ε * (q_hi - q_lo) ^ 3 := by
  intro q P' P'' coeff ε hε
  have hv_oo : v ∈ Ioo M.a 1 := ⟨(le_max_right ρ M.a).trans_lt hv_lo, hv_hi⟩
  have hmpos : (0 : ℝ) < M.m := M.toMarket.m_pos_real
  obtain ⟨δ, hδ_pos, hδ⟩ := propC1_small_pool_expansion M inv hv_oo ε hε
  have hF_cont : ContinuousAt M.F v := M.toMarket.F_continuousOn.continuousAt (Icc_mem_nhds hv_oo.1 hv_oo.2)
  have hF1_pos : 0 < 1 - M.F v := by
    have hFv1 : M.F v < 1 := by rw [← M.hF_1]; exact M.toMarket.F_strictMonoOn (Ioo_subset_Icc_self hv_oo) (right_mem_Icc.mpr M.ha1.le) hv_hi
    linarith
  have hF0_pos : 0 < M.F v - M.F (max ρ M.a) := by
    have hFv0 : M.F (max ρ M.a) < M.F v :=
      M.toMarket.F_strictMonoOn ⟨le_max_right ρ M.a, (hv_lo.trans hv_hi).le⟩ (Ioo_subset_Icc_self hv_oo) hv_lo
    linarith
  set rF := min (δ / 2) (min ((1 - M.F v) / (4 * (M.m : ℝ))) ((M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ))))
  have hrF_pos : 0 < rF := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hF_cont rF hrF_pos
  refine ⟨η, hη_pos, ?_⟩
  intro α β hlo hαv hvβ hβ1 hβα θ hρα hαβ hρ1 hSR
  have hα_close : |M.F α - M.F v| < rF := by
    simpa [Real.dist_eq] using hη (show dist α v < η by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have hβ_close : |M.F β - M.F v| < rF := by
    simpa [Real.dist_eq] using hη (show dist β v < η by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have hFβα_lt : M.F β - M.F α < 2 * rF := by linarith [(abs_lt.mp hα_close).1, (abs_lt.mp hβ_close).2]
  have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hη1 : M.F β - M.F α < (1 - M.F β) / (M.m : ℝ) := by
    have h3 : rF ≤ (1 - M.F v) / (4 * (M.m : ℝ)) := (min_le_right _ _).trans (min_le_left _ _)
    have h1 : 2 * rF ≤ (1 - M.F v) / (2 * (M.m : ℝ)) := by
      have heq : 2 * ((1 - M.F v) / (4 * (M.m : ℝ))) = (1 - M.F v) / (2 * (M.m : ℝ)) := by ring
      linarith
    have h2 : M.F β - M.F v < (1 - M.F v) / 2 := by
      have h4 : (1 - M.F v) / (4 * (M.m : ℝ)) ≤ (1 - M.F v) / 2 :=
        div_le_div_of_nonneg_left hF1_pos.le (by norm_num) (by linarith)
      linarith [(abs_lt.mp hβ_close).2]
    have h3' : (1 - M.F v) / (2 * (M.m : ℝ)) < (1 - M.F β) / (M.m : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hmpos]; nlinarith
    exact hFβα_lt.trans (h1.trans_lt h3')
  have hη2 : M.F β - M.F α < (M.F α - M.F (max ρ M.a)) / (M.m : ℝ) := by
    have h3 : rF ≤ (M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : 2 * rF ≤ (M.F v - M.F (max ρ M.a)) / (2 * (M.m : ℝ)) := by
      have heq : 2 * ((M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ))) = (M.F v - M.F (max ρ M.a)) / (2 * (M.m : ℝ)) := by ring
      linarith
    have h2 : M.F v - M.F α < (M.F v - M.F (max ρ M.a)) / 2 := by
      have h4 : (M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ)) ≤ (M.F v - M.F (max ρ M.a)) / 2 :=
        div_le_div_of_nonneg_left hF0_pos.le (by norm_num) (by linarith)
      linarith [(abs_lt.mp hα_close).1]
    have h3' : (M.F v - M.F (max ρ M.a)) / (2 * (M.m : ℝ)) < (M.F α - M.F (max ρ M.a)) / (M.m : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hmpos]; nlinarith
    exact hFβα_lt.trans (h1.trans_lt h3')
  obtain ⟨v₁, v₄, hband, hwidth⟩ :=
    propC1_narrow_pool_induces_interior_band_from_isSR M.toMarket hρ0 hlo hαβ hβ1 hη1 hη2 hSR
  have hrev_eq := int_sellerRev_single_band_eq_singleBandGain M.toMarket inv hρ0 hρα hαβ hβ1.le hSR hband
  refine ⟨v₁, v₄, hband, hwidth, ?_⟩
  dsimp only; rw [hrev_eq]
  set q_lo := (1 - M.F v₄) / (M.m : ℝ)
  set q_hi := (1 - M.F v₁) / (M.m : ℝ)
  have hv1_a : M.a ≤ v₁ := (le_max_right ρ M.a).trans hband.1.le
  have hF14 : M.F v₁ < M.F v₄ := M.toMarket.F_strictMonoOn ⟨hv1_a, (hband.2.1.trans hband.2.2.1).le⟩
    ⟨hv1_a.trans hband.2.1.le, hband.2.2.1.le⟩ hband.2.1
  have hq_lt : q_lo < q_hi := div_lt_div_of_pos_right (by linarith) hmpos
  have hF1v : M.F v₁ ≤ M.F v := M.toMarket.F_strictMonoOn.monotoneOn ⟨hv1_a, (hband.2.1.trans hband.2.2.1).le⟩
    (Ioo_subset_Icc_self hv_oo) (hband.2.2.2.1.trans hαv.le)
  have hFv4 : M.F v ≤ M.F v₄ := M.toMarket.F_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hv_oo)
    ⟨hv1_a.trans hband.2.1.le, hband.2.2.1.le⟩ (hvβ.le.trans hband.2.2.2.2.1)
  have hqlo_le : q_lo ≤ q := div_le_div_of_nonneg_right (by linarith) hmpos.le
  have hq_le_hi : q ≤ q_hi := div_le_div_of_nonneg_right (by linarith) hmpos.le
  have hgap_δ : q_hi - q_lo < δ := by
    have heq : q_hi - q_lo = (M.F v₄ - M.F v₁) / (M.m : ℝ) := by dsimp [q_lo, q_hi]; ring
    rw [heq]; linarith [min_le_left (δ / 2) (min ((1 - M.F v) / (4 * (M.m : ℝ))) ((M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ))))]
  have hlo_d : |q_lo - q| < δ := by rw [abs_of_nonpos (by linarith)]; linarith
  have hhi_d : |q_hi - q| < δ := by rw [abs_of_nonneg (by linarith)]; linarith
  exact hδ q_lo q_hi hq_lt hlo_d hhi_d

/-- **End-to-End Theorem 3(i) (Small Pools at Fixed `n`, `IsSR` + `sellerRev` Level)**:
Fix `M : SmoothMarket`, `0 ≤ ρ`, and `v ∈ (max ρ a, 1)`.
1. If `E(v) < X̄(m)`, then for every sufficiently narrow pool `(ρ, [(α, β)])` containing `v`
   and EVERY `IsSR` continuation `θ`, seller `0`'s revenue is STRICTLY LOWER than symmetric `SPA(ρ)^m`.
2. If `E(v) > X̄(m)`, then for every sufficiently narrow pool `(ρ, [(α, β)])` containing `v`
   and EVERY `IsSR` continuation `θ`, seller `0`'s revenue is STRICTLY HIGHER than symmetric `SPA(ρ)^m`. -/
theorem end_to_end_theorem3_small_pools (M : SmoothMarket) {ρ v : ℝ}
    (hρ0 : 0 ≤ ρ) (hv_lo : max ρ M.a < v) (hv_hi : v < 1) :
    (curvatureE M v < Xbar M.m →
      ∃ η > 0, ∀ (α β : ℝ) (hlo : max ρ M.a < α) (hαv : α < v) (hvβ : v < β) (hβ1 : β < 1),
        β - α < η →
        ∀ (θ : VisitStrategy M.toMarket),
          let hρα : ρ ≤ α := (le_max_left ρ M.a).trans hlo.le
          let hαβ : α < β := hαv.trans hvβ
          let hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1.le)
          IsSR M.toMarket (unilateralProfile M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) ρ hρ0 hρ1) θ →
          sellerRev M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) θ 0 <
            sellerRev M.toMarket (SPA ρ hρ0 hρ1) (uniformVisit M.toMarket) 0) ∧
    (Xbar M.m < curvatureE M v →
      ∃ η > 0, ∀ (α β : ℝ) (hlo : max ρ M.a < α) (hαv : α < v) (hvβ : v < β) (hβ1 : β < 1),
        β - α < η →
        ∀ (θ : VisitStrategy M.toMarket),
          let hρα : ρ ≤ α := (le_max_left ρ M.a).trans hlo.le
          let hαβ : α < β := hαv.trans hvβ
          let hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1.le)
          IsSR M.toMarket (unilateralProfile M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) ρ hρ0 hρ1) θ →
          sellerRev M.toMarket (SPA ρ hρ0 hρ1) (uniformVisit M.toMarket) 0 <
            sellerRev M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) θ 0) := by
  obtain ⟨inv⟩ := M.toMarket.exists_inverseDemand
  have hv_oo : v ∈ Ioo M.a 1 := ⟨(le_max_right ρ M.a).trans_lt hv_lo, hv_hi⟩
  have hmpos : (0 : ℝ) < M.m := M.toMarket.m_pos_real
  have hF_cont : ContinuousAt M.F v := M.toMarket.F_continuousOn.continuousAt (Icc_mem_nhds hv_oo.1 hv_oo.2)
  have hF1_pos : 0 < 1 - M.F v := by
    have hFv1 : M.F v < 1 := by rw [← M.hF_1]; exact M.toMarket.F_strictMonoOn (Ioo_subset_Icc_self hv_oo) (right_mem_Icc.mpr M.ha1.le) hv_hi
    linarith
  have hF0_pos : 0 < M.F v - M.F (max ρ M.a) := by
    have hFv0 : M.F (max ρ M.a) < M.F v :=
      M.toMarket.F_strictMonoOn ⟨le_max_right ρ M.a, (hv_lo.trans hv_hi).le⟩ (Ioo_subset_Icc_self hv_oo) hv_lo
    linarith
  set rF := min ((1 - M.F v) / (4 * (M.m : ℝ))) ((M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ)))
  have hrF_pos : 0 < rF := lt_min (by positivity) (by positivity)
  obtain ⟨η_band, hηb_pos, hηb⟩ := Metric.continuousAt_iff.mp hF_cont rF hrF_pos
  have hband_of : ∀ (α β : ℝ) (hlo : max ρ M.a < α) (hαv : α < v) (hvβ : v < β) (hβ1 : β < 1),
      β - α < η_band →
      ∀ (θ : VisitStrategy M.toMarket),
        let hρα : ρ ≤ α := (le_max_left ρ M.a).trans hlo.le
        let hαβ : α < β := hαv.trans hvβ
        let hρ1 : ρ ≤ 1 := hρα.trans (hαβ.le.trans hβ1.le)
        IsSR M.toMarket (unilateralProfile M.toMarket (singlePoolMech ρ α β hρ0 hρα hαβ hβ1.le) ρ hρ0 hρ1) θ →
        ∃ v₁ v₄ : ℝ, IsInteriorBand M.toMarket ρ α β θ v₁ v₄ ∧
          (M.F v₄ - M.F v₁) / (M.m : ℝ) ≤ M.F β - M.F α := by
    intro α β hlo hαv hvβ hβ1 hβα θ hρα hαβ hρ1 hSR
    have hα_close : |M.F α - M.F v| < rF := by
      simpa [Real.dist_eq] using hηb (show dist α v < η_band by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
    have hβ_close : |M.F β - M.F v| < rF := by
      simpa [Real.dist_eq] using hηb (show dist β v < η_band by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
    have hFβα_lt : M.F β - M.F α < 2 * rF := by linarith [(abs_lt.mp hα_close).1, (abs_lt.mp hβ_close).2]
    have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
    have hη1 : M.F β - M.F α < (1 - M.F β) / (M.m : ℝ) := by
      have h3 : rF ≤ (1 - M.F v) / (4 * (M.m : ℝ)) := min_le_left _ _
      have h1 : 2 * rF ≤ (1 - M.F v) / (2 * (M.m : ℝ)) := by
        have heq : 2 * ((1 - M.F v) / (4 * (M.m : ℝ))) = (1 - M.F v) / (2 * (M.m : ℝ)) := by ring
        linarith
      have h2 : M.F β - M.F v < (1 - M.F v) / 2 := by
        have h4 : (1 - M.F v) / (4 * (M.m : ℝ)) ≤ (1 - M.F v) / 2 :=
          div_le_div_of_nonneg_left hF1_pos.le (by norm_num) (by linarith)
        linarith [(abs_lt.mp hβ_close).2]
      have h3' : (1 - M.F v) / (2 * (M.m : ℝ)) < (1 - M.F β) / (M.m : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hmpos]; nlinarith
      exact hFβα_lt.trans (h1.trans_lt h3')
    have hη2 : M.F β - M.F α < (M.F α - M.F (max ρ M.a)) / (M.m : ℝ) := by
      have h3 : rF ≤ (M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ)) := min_le_right _ _
      have h1 : 2 * rF ≤ (M.F v - M.F (max ρ M.a)) / (2 * (M.m : ℝ)) := by
        have heq : 2 * ((M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ))) = (M.F v - M.F (max ρ M.a)) / (2 * (M.m : ℝ)) := by ring
        linarith
      have h2 : M.F v - M.F α < (M.F v - M.F (max ρ M.a)) / 2 := by
        have h4 : (M.F v - M.F (max ρ M.a)) / (4 * (M.m : ℝ)) ≤ (M.F v - M.F (max ρ M.a)) / 2 :=
          div_le_div_of_nonneg_left hF0_pos.le (by norm_num) (by linarith)
        linarith [(abs_lt.mp hα_close).1]
      have h3' : (M.F v - M.F (max ρ M.a)) / (2 * (M.m : ℝ)) < (M.F α - M.F (max ρ M.a)) / (M.m : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hmpos]; nlinarith
      exact hFβα_lt.trans (h1.trans_lt h3')
    exact propC1_narrow_pool_induces_interior_band_from_isSR M.toMarket hρ0 hlo hαβ hβ1 hη1 hη2 hSR
  have hthm := theorem5_small_pools M inv hv_lo hv_hi
  constructor
  · intro hE
    obtain ⟨η_sign, hηs_pos, hηs⟩ := hthm.1 hE
    refine ⟨min η_band η_sign, lt_min hηb_pos hηs_pos, ?_⟩
    intro α β hlo hαv hvβ hβ1 hβα θ hρα hαβ hρ1 hSR
    obtain ⟨v₁, v₄, hband, hwidth⟩ := hband_of α β hlo hαv hvβ hβ1 (lt_of_lt_of_le hβα (min_le_left _ _)) θ hSR
    have hrev := int_sellerRev_single_band_eq_singleBandGain M.toMarket inv hρ0 hρα hαβ hβ1.le hSR hband
    have hneg := hηs α β v₁ v₄ hband.1 hband.2.2.2.1 hαv hvβ hband.2.2.2.2.1 hband.2.2.1
      (lt_of_lt_of_le hβα (min_le_right _ _)) hwidth
    linarith
  · intro hE
    obtain ⟨η_sign, hηs_pos, hηs⟩ := hthm.2 hE
    refine ⟨min η_band η_sign, lt_min hηb_pos hηs_pos, ?_⟩
    intro α β hlo hαv hvβ hβ1 hβα θ hρα hαβ hρ1 hSR
    obtain ⟨v₁, v₄, hband, hwidth⟩ := hband_of α β hlo hαv hvβ hβ1 (lt_of_lt_of_le hβα (min_le_left _ _)) θ hSR
    have hrev := int_sellerRev_single_band_eq_singleBandGain M.toMarket inv hρ0 hρα hαβ hβ1.le hSR hband
    have hpos := hηs α β v₁ v₄ hband.1 hband.2.2.2.1 hαv hvβ hband.2.2.2.2.1 hband.2.2.1
      (lt_of_lt_of_le hβα (min_le_right _ _)) hwidth
    linarith

end PropC1BugFixAndEndToEnd

/-! ### Part 3: Example 1 Monopoly-Ironing Gap (`CoveredMarkets.lean:3137`) -/

section Example1Gap

/-- **Example 1 Global Positivity of Myerson's Virtual Valuation (`example1_psi1_min_pos`)**:
In `example1_pareto_market n hn`, Myerson's virtual valuation `ψ₁(v)` satisfies
`1273 / 2673 ≤ ψ₁(v)` everywhere on `[1/2, 1]`, with exact minimum `1273 / 2673 > 0` attained at
`v* = 1/2 + 91 / 1782`. Consequently `0 < ψ₁(v)` everywhere on `[1/2, 1]`, ruling out monopoly
withholding while `example1_monopolist_irons` establishes ironing on `[1/2, 1/2 + 91/1782)`. -/
theorem example1_psi1_min_pos (n : ℕ) (hn : 2 ≤ n) :
    let M := (example1_pareto_market n hn).toMarket
    (∀ v ∈ Icc (1 / 2 : ℝ) 1, (1273 : ℝ) / 2673 ≤ M.psi1 v) ∧
    M.psi1 (1 / 2 + 91 / 1782) = 1273 / 2673 ∧
    (∀ v ∈ Icc (1 / 2 : ℝ) 1, 0 < M.psi1 v) := by
  intro M
  have hformula : ∀ v ∈ Icc (1 / 2 : ℝ) 1,
      M.psi1 v - 1273 / 2673 =
        (3 * Real.sqrt (ex1U v) - 10) ^ 2 * (3 * Real.sqrt (ex1U v) + 5) / 26730 := by
    intro v hv
    have hU_pos : 0 < ex1U v := by unfold ex1U; linarith [hv.1]
    set r := Real.sqrt (ex1U v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hU_pos
    have hr_sq : r ^ 2 = 1 + 198 * (v - 1 / 2) := Real.sq_sqrt hU_pos.le
    have hv_eq : v = (r ^ 2 + 98) / 198 := by linarith
    have hF_raw : ex1F v = (10 / 9 : ℝ) * (1 - r⁻¹) := by
      unfold ex1F ex1F_raw ex1S
      split_ifs with hle
      · have hveq : v = 1 / 2 := le_antisymm hle hv.1
        have hr1 : r = 1 := by
          dsimp only [r]; unfold ex1U; rw [hveq]; norm_num
        rw [hr1]; norm_num
      · rfl
    have hf_raw : ex1f v = 110 * (r⁻¹) ^ 3 := by
      unfold ex1f ex1f_raw ex1S
      rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hv.1))]
    unfold M Market.psi1
    change v - (1 - ex1F v) / ex1f v - 1273 / 2673 = _
    rw [hF_raw, hf_raw, hv_eq]
    field_simp [hr_pos.ne']
    ring
  have hge : ∀ v ∈ Icc (1 / 2 : ℝ) 1, (1273 : ℝ) / 2673 ≤ M.psi1 v := by
    intro v hv
    have h := hformula v hv
    have hU_pos : 0 < ex1U v := by unfold ex1U; linarith [hv.1]
    have hr_pos : 0 < Real.sqrt (ex1U v) := Real.sqrt_pos.mpr hU_pos
    have hnn : 0 ≤ (3 * Real.sqrt (ex1U v) - 10) ^ 2 * (3 * Real.sqrt (ex1U v) + 5) / 26730 := by
      positivity
    linarith
  have hattain : M.psi1 (1 / 2 + 91 / 1782) = 1273 / 2673 := by
    have hmem : (1 / 2 + 91 / 1782 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 := by constructor <;> norm_num
    have h := hformula (1 / 2 + 91 / 1782) hmem
    have hU_val : ex1U (1 / 2 + 91 / 1782) = (10 / 3 : ℝ) ^ 2 := by unfold ex1U; norm_num
    rw [hU_val, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 3)] at h
    linarith
  exact ⟨hge, hattain, fun v hv => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1273 / 2673) (hge v hv)⟩

end Example1Gap

/-! ### Part 4: End-to-End `sellerRev` Bridges for Main-Paper Results -/

section EndToEndMainBridges

/-- **Helper (Zero Excess Supply at Any Uniform Non-Straddled Point via `hierarchical_border_eq`)**:
When `ρ ≤ mech.r` and `θ` is `IsSR` for `(mech, SPA(ρ)^{m-1})`, at every point
`v ∈ [max ρ M.a, 1]` where `effDist M θ 0 v = M.A v` and no open pool `I ∈ mech.pools` straddles
`v`, the quantity-path excess supply vanishes: `excessSupply M C.t (C.q v) = 0`. -/
theorem excessSupply_zero_at_uniform_point (M : Market) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mech : HierarchicalMech) (hρr : ρ ≤ mech.r) (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ)
    {v : ℝ} (hv : v ∈ Icc (max ρ M.a) 1)
    (hF1_eq : effDist M θ 0 v = M.A v)
    (hnopool : ∀ I ∈ mech.pools, I.α < v → v < I.β → effDist M θ 0 I.α = effDist M θ 0 v) :
    let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 mech θ hSR
    excessSupply M C.t (C.q v) = 0 := by
  intro C
  have hvh : C.v_hat = C.v_bar := int_v_hat_eq_v_bar_of_rho_le_r M ρ hρ0 hρ1 mech θ hSR hρr
  have hvbar : C.v_bar = max ρ M.a := by
    show max (min mech.r ρ) M.a = max ρ M.a; rw [min_eq_right hρr]
  have hv_vh : v ∈ Icc C.v_hat 1 := by rw [hvh, hvbar]; exact hv
  have hv_a : v ∈ Icc M.a 1 := ⟨(le_max_right ρ M.a).trans hv.1, hv.2⟩
  have hbelow_r : ∀ᵐ u ∂(volume.restrict (Icc v mech.r)), θ.θ 0 u = 0 := by
    have hC := C.hθ_below_r
    have hsub : Icc v mech.r ⊆ Icc (max (min mech.r ρ) M.a) mech.r :=
      Icc_subset_Icc_left (by rw [min_eq_right hρr]; exact hv.1)
    exact ae_mono (Measure.restrict_mono hsub le_rfl) hC
  have hbeq : ∫ u in v..1, alloc M mech C.F1 u * C.w1 u = h_n M.n (C.T v) :=
    hierarchical_border_eq M mech θ 0 hv_a hbelow_r hnopool
  have hid := C.prop3_border_identity hv_vh
  have heq_alloc : ∫ u in v..1, (C.F_riv u) ^ (M.n - 1) * C.w1 u =
      ∫ u in v..1, alloc M mech C.F1 u * C.w1 u := by
    rw [intervalIntegral.integral_of_le hv.2, intervalIntegral.integral_of_le hv.2,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    change ∀ᵐ u ∂(volume.restrict (Icc v 1)), (C.F_riv u) ^ (M.n - 1) * C.w1 u = alloc M mech C.F1 u * C.w1 u
    have hxa := (ae_restrict_iff' measurableSet_Icc).mp C.hx_above
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hxa] with u hu hmem
    rcases eq_or_lt_of_le (θ.hnonneg 0 u) with h0 | hpos
    · show C.F_riv u ^ (M.n - 1) * (θ.θ 0 u * M.f u) = alloc M mech C.F1 u * (θ.θ 0 u * M.f u)
      rw [← h0, zero_mul, mul_zero, mul_zero]
    · exact (hu ⟨hv_vh.1.trans hmem.1, hmem.2⟩ hpos).symm ▸ rfl
  have hTq_eq : C.T v = C.q v := by
    have hFriv_A : C.F_riv v = M.A v := by
      show FrivOf M (effDist M θ 0) v = M.A v
      unfold FrivOf Market.A; rw [hF1_eq]; unfold Market.A
      have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
    show 1 - effDist M θ 0 v = 1 - C.F_riv v
    rw [hF1_eq, hFriv_A]
  rw [heq_alloc, hbeq, hTq_eq, sub_self, zero_mul, add_zero] at hid
  linarith

/-- **End-to-End Multi-Pool Theorem 1 (Global `ψ_m` Monotonicity)**:
Given ANY multi-pool hierarchical mechanism `mech` with `mech.r = ρ` (`0 ≤ ρ < 1`), ANY `IsSR`
continuation `θ` whose pools stay interior (so `effDist M θ 0 (max ρ M.a) = M.A (max ρ M.a)`,
automatic whenever `θ` is uniform near `max ρ M.a`), and nondecreasing `M.psi` on
`[max ρ M.a, 1]`:
`sellerRev M mech θ 0 ≤ sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0`. -/
theorem end_to_end_theorem1_interior_pools (M : Market) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mech : HierarchicalMech) (hr_eq : mech.r = ρ)
    (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ)
    (hF1_bot : effDist M θ 0 (max ρ M.a) = M.A (max ρ M.a))
    (hpsi : MonotoneOn M.psi (Icc (max ρ M.a) 1)) :
    sellerRev M mech θ 0 ≤ sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0 := by
  obtain ⟨P⟩ := M.exists_inverseDemand
  let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 mech θ hSR
  have hvh : C.v_hat = C.v_bar := int_v_hat_eq_v_bar_of_rho_le_r M ρ hρ0 hρ1 mech θ hSR hr_eq.ge
  have hvbar : C.v_bar = max ρ M.a := by show max (min mech.r ρ) M.a = max ρ M.a; rw [hr_eq, min_self]
  have hB1 := lemmaB1_indifferent C hvh
  set q_ρ := (1 - M.F (max ρ M.a)) / (M.m : ℝ)
  have hmax_mem : max ρ M.a ∈ Icc M.a 1 := ⟨le_max_right _ _, max_le hρ1.le M.ha1.le⟩
  have hq_ρ_nn : 0 ≤ q_ρ := div_nonneg (sub_nonneg.mpr (M.F_mem_Icc hmax_mem).2) M.m_pos_real.le
  have hmq_ρ_le1 : (M.m : ℝ) * q_ρ ≤ 1 := by
    have h1 : (M.m : ℝ) * q_ρ = 1 - M.F (max ρ M.a) := by
      dsimp only [q_ρ]; field_simp [M.m_pos_real.ne']
    rw [h1]; linarith [(M.F_mem_Icc hmax_mem).1]
  have hFriv_bot : C.F_riv (max ρ M.a) = M.A (max ρ M.a) := by
    show FrivOf M (effDist M θ 0) (max ρ M.a) = M.A (max ρ M.a)
    unfold FrivOf Market.A; rw [hF1_bot]; unfold Market.A
    have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
  have ht0_eq : C.t0 = q_ρ := by show 1 - effDist M θ 0 C.v_bar = q_ρ; rw [hvbar, hF1_bot]; unfold Market.A; ring
  have hq0_eq : C.q0 = q_ρ := by show 1 - C.F_riv C.v_hat = q_ρ; rw [hvh, hvbar, hFriv_bot]; unfold Market.A; ring
  have hzeromean : ∫ u in (0 : ℝ)..q_ρ, (C.t u - u) * (1 - u) ^ (M.n - 2) = 0 := by
    have hE := hB1.2
    rw [hq0_eq, ht0_eq] at hE
    have hgap0 : convexityGap M.n q_ρ q_ρ = 0 := by unfold convexityGap; ring
    rw [hgap0, neg_zero] at hE
    unfold excessSupply at hE
    exact (mul_eq_zero.mp hE).resolve_left M.n_sub_one_pos_real.ne'
  have hborder : BorderFeasible M q_ρ C.t := by rw [← hq0_eq]; exact prop3_border_q C
  have ht_range : ∀ q ∈ Icc (0 : ℝ) q_ρ, C.t q ∈ Icc (0 : ℝ) q_ρ := fun q hq => by
    rw [← ht0_eq]; exact C.t_mem_Icc (hq0_eq ▸ hq)
  have ht_int : IntervalIntegrable C.t volume 0 q_ρ :=
    ((C.t_monotoneOn.mono (by rw [hq0_eq])).mono (by rw [uIcc_of_le hq_ρ_nn])).intervalIntegrable
  have hPit_int : IntervalIntegrable (fun q => M.cournotRev P.P (C.t q) q * M.W q) volume 0 q_ρ := by
    -- Bounded a.e. strongly measurable since `C.t` is monotone on `[0, q_ρ]`
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hq_ρ_nn]
    have ht_meas : AEMeasurable C.t (volume.restrict (Icc (0 : ℝ) q_ρ)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hq_ρ_nn).mp ht_int).aemeasurable
    let Pext : ℝ → ℝ := fun z => P.P (max 0 (min 1 z))
    have hPext_cont : Continuous Pext :=
      P.hP_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    have harg_mem : ∀ q ∈ Icc (0 : ℝ) q_ρ, C.t q + ((M.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := fun q hq =>
      ⟨by nlinarith [(ht_range q hq).1, hq.1, M.m_sub_one_pos_real],
       by nlinarith [(ht_range q hq).2, hq.2, M.m_sub_one_pos_real]⟩
    have hP_meas : AEMeasurable (fun q => P.P (C.t q + ((M.m : ℝ) - 1) * q)) (volume.restrict (Icc (0 : ℝ) q_ρ)) := by
      refine (hPext_cont.measurable.comp_aemeasurable (ht_meas.add (aemeasurable_id.const_mul ((M.m : ℝ) - 1)))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hm := harg_mem q hq
      simp only [Function.comp_apply, Pi.add_apply, id_eq, Pext, min_eq_right hm.2, max_eq_right hm.1]
    have hfun_meas : AEStronglyMeasurable (fun q => M.cournotRev P.P (C.t q) q * M.W q)
        (volume.restrict (Icc (0 : ℝ) q_ρ)) :=
      ((ht_meas.mul hP_meas).mul M.W_continuous.measurable.aemeasurable).aestronglyMeasurable
    have hq_le1 : q_ρ ≤ 1 := by
      have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
      nlinarith
    refine IntegrableOn.of_bound measure_Icc_lt_top hfun_meas (q_ρ * 1 * ((M.n : ℝ) * ((M.n : ℝ) - 1)))
      (ae_restrict_of_forall_mem measurableSet_Icc (fun q hq => ?_))
    have htq := ht_range q hq; have hPm := P.hP_mem _ (harg_mem q hq)
    have hPnn : 0 ≤ P.P (C.t q + ((M.m : ℝ) - 1) * q) := M.ha0.trans hPm.1
    have hWnn : 0 ≤ M.W q := M.W_nonneg (hq.2.trans hq_le1)
    have hWle : M.W q ≤ (M.n : ℝ) * ((M.n : ℝ) - 1) := by
      unfold Market.W
      have : (1 - q) ^ (M.n - 2) ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
      nlinarith [mul_nonneg M.n_pos_real.le M.n_sub_one_pos_real.le]
    unfold Market.cournotRev; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg htq.1 hPnn) hWnn)]
    exact mul_le_mul (mul_le_mul htq.2 hPm.2 hPnn hq_ρ_nn) hWle hWnn (mul_nonneg hq_ρ_nn zero_le_one)
  have hid_int : IntervalIntegrable (fun q => M.cournotRev P.P q q * M.W q) volume 0 q_ρ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hq_ρ_nn]
    have haff : ContinuousOn (fun q : ℝ => q + ((M.m : ℝ) - 1) * q) (Icc (0 : ℝ) q_ρ) :=
      continuousOn_id.add (continuousOn_const.mul continuousOn_id)
    have hcont : ContinuousOn (fun q => M.cournotRev P.P q q * M.W q) (Icc (0 : ℝ) q_ρ) := by
      unfold Market.cournotRev
      exact (continuousOn_id.mul (P.hP_cont.comp haff
        (fun q hq => ⟨by nlinarith [hq.1, M.m_sub_one_pos_real], by nlinarith [hq.2, M.m_sub_one_pos_real]⟩))).mul
        M.W_continuous.continuousOn
    exact hcont.integrableOn_Icc
  have hP_mq : P.P ((M.m : ℝ) * q_ρ) = max ρ M.a := by
    have h1 : (M.m : ℝ) * q_ρ = 1 - M.F (max ρ M.a) := by dsimp only [q_ρ]; field_simp [M.m_pos_real.ne']
    rw [h1, P.hP_left (max ρ M.a) hmax_mem]
  have hle := theorem1_interior_pools_cournot_global M P q_ρ hq_ρ_nn hmq_ρ_le1
    ht_range ht_int hPit_int hborder hzeromean (hP_mq.symm ▸ hpsi)
  have hrev_dev := (prop3_quantity_path_rev C P).1
  change sellerRev M mech θ 0 = pathRev M P.P ρ C.q0 C.t0 C.ell C.t at hrev_dev
  have hrev_sym := int_sellerRev_symmetric_SPA M P ρ hρ0 hρ1
  dsimp only at hrev_sym
  rw [hrev_dev, hrev_sym, hq0_eq, ht0_eq, hB1.1]
  have hdiff := theorem1_part_i_exact_diff M P ρ q_ρ hPit_int hid_int
  linarith

/-- **End-to-End Multi-Pool Theorem 1 (Merged-Band Decomposition with Local `ψ_m` Monotonicity)**:
Given ANY multi-pool hierarchical mechanism `mech` with `mech.r = ρ`, ANY `IsSR` continuation `θ`,
and ANY finite list of pairwise disjoint merged bands `bands_v` in `[max ρ M.a, 1]` outside which
`effDist M θ 0 v = M.A v` and whose endpoints are not straddled by open pools of `mech`:
1. `excessSupply M C.t (C.q b.1) = 0` and `excessSupply M C.t (C.q b.2) = 0` at every band endpoint
   (via `hierarchical_border_eq`).
2. If `M.psi` is nondecreasing on each band `[b.1, b.2]`, then
   `sellerRev M mech θ 0 ≤ sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0`. -/
theorem end_to_end_theorem1_merged_bands (M : Market) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mech : HierarchicalMech) (hr_eq : mech.r = ρ)
    (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ)
    (bands_v : List (ℝ × ℝ))
    (hbands_in : ∀ b ∈ bands_v, max ρ M.a ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ 1)
    (hbands_disj : bands_v.Pairwise (fun b₁ b₂ => b₁.2 ≤ b₂.1 ∨ b₂.2 ≤ b₁.1))
    (hF1_off : ∀ v ∈ Icc (max ρ M.a) 1, (∀ b ∈ bands_v, ¬ (b.1 < v ∧ v < b.2)) → effDist M θ 0 v = M.A v)
    (hnopool_end : ∀ b ∈ bands_v, ∀ I ∈ mech.pools,
      (I.α < b.1 → b.1 < I.β → effDist M θ 0 I.α = effDist M θ 0 b.1) ∧
      (I.α < b.2 → b.2 < I.β → effDist M θ 0 I.α = effDist M θ 0 b.2))
    (hpsi : ∀ b ∈ bands_v, MonotoneOn M.psi (Icc b.1 b.2)) :
    let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 mech θ hSR
    (∀ b ∈ bands_v, excessSupply M C.t (C.q b.1) = 0 ∧ excessSupply M C.t (C.q b.2) = 0) ∧
    sellerRev M mech θ 0 ≤ sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0 := by
  intro C
  obtain ⟨P⟩ := M.exists_inverseDemand
  have hvh : C.v_hat = C.v_bar := int_v_hat_eq_v_bar_of_rho_le_r M ρ hρ0 hρ1 mech θ hSR hr_eq.ge
  have hvbar : C.v_bar = max ρ M.a := by show max (min mech.r ρ) M.a = max ρ M.a; rw [hr_eq, min_self]
  have hB1 := lemmaB1_indifferent C hvh
  set q_ρ := (1 - M.F (max ρ M.a)) / (M.m : ℝ)
  have hmax_mem : max ρ M.a ∈ Icc M.a 1 := ⟨le_max_right _ _, max_le hρ1.le M.ha1.le⟩
  have hq_ρ_nn : 0 ≤ q_ρ := div_nonneg (sub_nonneg.mpr (M.F_mem_Icc hmax_mem).2) M.m_pos_real.le
  have hmq_ρ_le1 : (M.m : ℝ) * q_ρ ≤ 1 := by
    have h1 : (M.m : ℝ) * q_ρ = 1 - M.F (max ρ M.a) := by dsimp only [q_ρ]; field_simp [M.m_pos_real.ne']
    rw [h1]; linarith [(M.F_mem_Icc hmax_mem).1]
  have hF1_bot : effDist M θ 0 (max ρ M.a) = M.A (max ρ M.a) :=
    hF1_off (max ρ M.a) (left_mem_Icc.mpr (max_le hρ1.le M.ha1.le))
      (fun b hb h => by linarith [(hbands_in b hb).1, h.1])
  have hFriv_of_A : ∀ v, effDist M θ 0 v = M.A v → C.F_riv v = M.A v := fun v hv => by
    show FrivOf M (effDist M θ 0) v = M.A v
    unfold FrivOf Market.A; rw [hv]; unfold Market.A
    have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
  have hq_of_A : ∀ v, effDist M θ 0 v = M.A v → C.q v = (1 - M.F v) / (M.m : ℝ) := fun v hv => by
    show 1 - C.F_riv v = _; rw [hFriv_of_A v hv]; unfold Market.A; ring
  have hT_of_A : ∀ v, effDist M θ 0 v = M.A v → C.T v = (1 - M.F v) / (M.m : ℝ) := fun v hv => by
    show 1 - effDist M θ 0 v = _; rw [hv]; unfold Market.A; ring
  have ht0_eq : C.t0 = q_ρ := by show C.T C.v_bar = q_ρ; rw [hvbar, hT_of_A _ hF1_bot]
  have hq0_eq : C.q0 = q_ρ := by show C.q C.v_hat = q_ρ; rw [hvh, hvbar, hq_of_A _ hF1_bot]
  -- Disjointness implies no band endpoint lies strictly inside any other band
  have hpw := pgc_list_pairwise_symm (fun _ _ h => Or.symm h) hbands_disj
  have hF1_end : ∀ b ∈ bands_v, effDist M θ 0 b.1 = M.A b.1 ∧ effDist M θ 0 b.2 = M.A b.2 := by
    intro b hb
    have hbin := hbands_in b hb
    refine ⟨hF1_off b.1 ⟨hbin.1, hbin.2.1.trans hbin.2.2⟩ (fun b' hb' h => ?_),
      hF1_off b.2 ⟨hbin.1.trans hbin.2.1, hbin.2.2⟩ (fun b' hb' h => ?_)⟩
    · by_cases heq : b' = b
      · subst heq; linarith [h.1]
      · rcases hpw b hb b' hb' (Ne.symm heq) with h1 | h2 <;> linarith [h.1, h.2, hbin.2.1]
    · by_cases heq : b' = b
      · subst heq; linarith [h.2]
      · rcases hpw b hb b' hb' (Ne.symm heq) with h1 | h2 <;> linarith [h.1, h.2, hbin.2.1]
  have hend_excess : ∀ b ∈ bands_v, excessSupply M C.t (C.q b.1) = 0 ∧ excessSupply M C.t (C.q b.2) = 0 := by
    intro b hb
    have hbin := hbands_in b hb
    have hFe := hF1_end b hb
    exact ⟨excessSupply_zero_at_uniform_point M hρ0 hρ1 mech hr_eq.ge θ hSR
        ⟨hbin.1, hbin.2.1.trans hbin.2.2⟩ hFe.1 (fun I hI => (hnopool_end b hb I hI).1),
      excessSupply_zero_at_uniform_point M hρ0 hρ1 mech hr_eq.ge θ hSR
        ⟨hbin.1.trans hbin.2.1, hbin.2.2⟩ hFe.2 (fun I hI => (hnopool_end b hb I hI).2)⟩
  refine ⟨hend_excess, ?_⟩
  -- Map `bands_v` to quantity bands `bands_q` and apply `theorem1_interior_pools_cournot`!
  let toQ : ℝ × ℝ → ℝ × ℝ := fun b => ((1 - M.F b.2) / (M.m : ℝ), (1 - M.F b.1) / (M.m : ℝ))
  let bands_q := bands_v.map toQ
  have hbq_in : ∀ bq ∈ bands_q, 0 ≤ bq.1 ∧ bq.1 ≤ bq.2 ∧ bq.2 ≤ q_ρ := by
    intro bq hbq; rw [List.mem_map] at hbq; obtain ⟨b, hb, rfl⟩ := hbq
    have hbin := hbands_in b hb
    have hb1_a : b.1 ∈ Icc M.a 1 := ⟨(le_max_right _ _).trans hbin.1, hbin.2.1.trans hbin.2.2⟩
    have hb2_a : b.2 ∈ Icc M.a 1 := ⟨(le_max_right _ _).trans (hbin.1.trans hbin.2.1), hbin.2.2⟩
    refine ⟨div_nonneg (sub_nonneg.mpr (M.F_mem_Icc hb2_a).2) M.m_pos_real.le,
      div_le_div_of_nonneg_right (sub_le_sub_left (M.F_strictMonoOn.monotoneOn hb1_a hb2_a hbin.2.1) 1) M.m_pos_real.le,
      div_le_div_of_nonneg_right (sub_le_sub_left (M.F_strictMonoOn.monotoneOn hmax_mem hb1_a hbin.1) 1) M.m_pos_real.le⟩
  have hbq_disj : bands_q.Pairwise (fun b₁ b₂ => b₁.2 ≤ b₂.1 ∨ b₂.2 ≤ b₁.1) := by
    rw [List.pairwise_map]
    refine hbands_disj.imp_of_mem (fun {b₁ b₂} hb₁ hb₂ h => ?_)
    have h1 := hbands_in b₁ hb₁; have h2 := hbands_in b₂ hb₂
    rcases h with hle | hge
    · right
      exact div_le_div_of_nonneg_right (sub_le_sub_left
        (M.F_strictMonoOn.monotoneOn ⟨(le_max_right _ _).trans (h1.1.trans h1.2.1), h1.2.2⟩
          ⟨(le_max_right _ _).trans h2.1, h2.2.1.trans h2.2.2⟩ hle) 1) M.m_pos_real.le
    · left
      exact div_le_div_of_nonneg_right (sub_le_sub_left
        (M.F_strictMonoOn.monotoneOn ⟨(le_max_right _ _).trans (h2.1.trans h2.2.1), h2.2.2⟩
          ⟨(le_max_right _ _).trans h1.1, h1.2.1.trans h1.2.2⟩ hge) 1) M.m_pos_real.le
  -- Define `t_clean`, equal to `C.t q` on open bands `Ioo bq.1 bq.2` and `q` outside them.
  -- `t_clean` agrees with `C.t` off the finite set of left endpoints `bq.1` (hence a.e. on `[0, q_ρ]`)
  -- and is globally `MonotoneOn` on `[0, q_ρ]`.
  classical
  let inOpen : ℝ → Prop := fun q => ∃ bq ∈ bands_q, bq.1 < q ∧ q < bq.2
  let t_clean : ℝ → ℝ := fun q => if inOpen q then C.t q else q
  have ht_inOpen_bounds : ∀ bq ∈ bands_q, ∀ q ∈ Ioo bq.1 bq.2, C.t q ∈ Icc bq.1 bq.2 := by
    intro bq hbq q hq
    rw [List.mem_map] at hbq; obtain ⟨b, hb, rfl⟩ := hbq
    have hbin := hbands_in b hb
    have hFe := hF1_end b hb
    have hq_b1 : C.q b.1 = (toQ b).2 := hq_of_A b.1 hFe.1
    have hq_b2 : C.q b.2 = (toQ b).1 := hq_of_A b.2 hFe.2
    have hT_b1 : C.T b.1 = (toQ b).2 := hT_of_A b.1 hFe.1
    have hT_b2 : C.T b.2 = (toQ b).1 := hT_of_A b.2 hFe.2
    have hq_mem : q ∈ Icc (0 : ℝ) C.q0 := by
      have hin := hbq_in (toQ b) (List.mem_map_of_mem hb)
      rw [hq0_eq]; exact ⟨hin.1.trans hq.1.le, hq.2.le.trans hin.2.2⟩
    have hspec := C.vOfQ_spec hq_mem
    have hb1_mem : b.1 ∈ Icc C.v_hat 1 := ⟨by rw [hvh, hvbar]; exact hbin.1, hbin.2.1.trans hbin.2.2⟩
    have hb2_mem : b.2 ∈ Icc C.v_hat 1 := ⟨by rw [hvh, hvbar]; exact hbin.1.trans hbin.2.1, hbin.2.2⟩
    have hv_le_b2 : C.vOfQ q ≤ b.2 := by
      by_contra hgt; push Not at hgt
      have hle := C.q_antitoneOn_vhat hb2_mem hspec.1 hgt.le
      rw [hspec.2, hq_b2] at hle; linarith [hq.1]
    have hb1_le_v : b.1 ≤ C.vOfQ q := by
      by_contra hlt; push Not at hlt
      have hge := C.q_antitoneOn_vhat hspec.1 hb1_mem hlt.le
      rw [hspec.2, hq_b1] at hge; linarith [hq.2]
    have hT_anti : AntitoneOn C.T (Iic 1) := fun x hx y hy hxy => by
      unfold UnilateralContinuation.T UnilateralContinuation.F1
      linarith [vs_effDist_monotoneOn C.θ C.j0 hx hy hxy]
    exact ⟨by rw [← hT_b2]; exact hT_anti hspec.1.2 hb2_mem.2 hv_le_b2,
           by rw [← hT_b1]; exact hT_anti hb1_mem.2 hspec.1.2 hb1_le_v⟩
  have hpw_q := pgc_list_pairwise_symm (fun _ _ h => Or.symm h) hbq_disj
  have ht_clean_mono : MonotoneOn t_clean (Icc (0 : ℝ) q_ρ) := by
    intro x hx y hy hxy
    by_cases hox : inOpen x <;> by_cases hoy : inOpen y
    · simp only [t_clean, hox, hoy, ↓reduceIte]
      obtain ⟨bx, hbx, hx1, hx2⟩ := hox
      obtain ⟨by_, hby, hy1, hy2⟩ := hoy
      by_cases heq : bx = by_
      · exact C.t_monotoneOn (hq0_eq ▸ hx) (hq0_eq ▸ hy) hxy
      · rcases hpw_q bx hbx by_ hby heq with hle | hge
        · exact (ht_inOpen_bounds bx hbx x ⟨hx1, hx2⟩).2.trans (hle.trans (ht_inOpen_bounds by_ hby y ⟨hy1, hy2⟩).1)
        · linarith
    · simp only [t_clean, hox, hoy, ↓reduceIte]
      obtain ⟨bx, hbx, hx1, hx2⟩ := hox
      have hle : bx.2 ≤ y := by
        by_contra hlt; push Not at hlt; exact hoy ⟨bx, hbx, hx1.trans_le hxy, hlt⟩
      exact (ht_inOpen_bounds bx hbx x ⟨hx1, hx2⟩).2.trans hle
    · simp only [t_clean, hox, hoy, ↓reduceIte]
      obtain ⟨by_, hby, hy1, hy2⟩ := hoy
      have hle : x ≤ by_.1 := by
        by_contra hgt; push Not at hgt; exact hox ⟨by_, hby, hgt, hxy.trans_lt hy2⟩
      exact hle.trans (ht_inOpen_bounds by_ hby y ⟨hy1, hy2⟩).1
    · simp only [t_clean, hox, hoy, ↓reduceIte]; exact hxy
  have ht_clean_off : ∀ q ∈ Icc (0 : ℝ) q_ρ, (∀ bq ∈ bands_q, ¬(bq.1 < q ∧ q < bq.2)) → t_clean q = q := by
    intro q _ hoff
    have hnot : ¬ inOpen q := fun ⟨bq, hbq, h1, h2⟩ => hoff bq hbq ⟨h1, h2⟩
    simp only [t_clean, hnot, ↓reduceIte]
  -- `t_clean` agrees with `C.t` off the finite set `S_end = {bq.1 | bq ∈ bands_q}`
  let S_end : Set ℝ := (bands_q.map Prod.fst).toFinset
  have hS_meas0 : volume S_end = 0 := (Finset.finite_toSet _).measure_zero volume
  have ht_clean_eq_off_end : ∀ q ∈ Icc (0 : ℝ) q_ρ, q ∉ S_end → t_clean q = C.t q := by
    intro q hqv hqnot
    by_cases ho : inOpen q
    · simp only [t_clean, ho, ↓reduceIte]
    · simp only [t_clean, ho, ↓reduceIte]
      have hspec := C.vOfQ_spec (hq0_eq ▸ hqv)
      have hv_mem : C.vOfQ q ∈ Icc (max ρ M.a) 1 := by rw [← hvbar, ← hvh]; exact hspec.1
      have hnot_band : ∀ b ∈ bands_v, ¬(b.1 < C.vOfQ q ∧ C.vOfQ q < b.2) := by
        intro b hb ⟨h1, h2⟩
        have hbin := hbands_in b hb
        have hFe := hF1_end b hb
        have hq_b1 : C.q b.1 = (toQ b).2 := hq_of_A b.1 hFe.1
        have hq_b2 : C.q b.2 = (toQ b).1 := hq_of_A b.2 hFe.2
        have hq_le_b1 : q ≤ (toQ b).2 := by
          rw [← hspec.2, ← hq_b1]
          exact C.q_antitoneOn_vhat ⟨by rw [hvh, hvbar]; exact hbin.1, hbin.2.1.trans hbin.2.2⟩ hspec.1 h1.le
        have hq_ge_b2 : (toQ b).1 ≤ q := by
          rw [← hspec.2, ← hq_b2]
          exact C.q_antitoneOn_vhat hspec.1 ⟨by rw [hvh, hvbar]; exact hbin.1.trans hbin.2.1, hbin.2.2⟩ h2.le
        have hlt_b1 : q < (toQ b).2 := lt_of_le_of_ne hq_le_b1 (fun heq => by
          have hle_vo : C.vOfQ q ≤ b.1 :=
            csInf_le (s := {v ∈ Icc C.v_hat 1 | C.q v ≤ q}) ⟨C.v_hat, fun w hw => hw.1.1⟩
              ⟨⟨by rw [hvh, hvbar]; exact hbin.1, hbin.2.1.trans hbin.2.2⟩, by rw [hq_b1, heq]⟩
          linarith)
        have hne_b2 : q ≠ (toQ b).1 := fun heq => hqnot (by
          dsimp only [S_end]; rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
          exact ⟨toQ b, List.mem_map_of_mem hb, heq.symm⟩)
        exact ho ⟨toQ b, List.mem_map_of_mem hb, lt_of_le_of_ne hq_ge_b2 hne_b2.symm, hlt_b1⟩
      have hF1_vo := hF1_off (C.vOfQ q) hv_mem hnot_band
      symm
      show C.T (C.vOfQ q) = q
      rw [hT_of_A _ hF1_vo, ← hq_of_A _ hF1_vo, hspec.2]
  have hae_clean : ∀ᵐ q ∂volume, q ∈ Icc (0 : ℝ) q_ρ → t_clean q = C.t q := by
    have hnot_ae : ∀ᵐ q ∂volume, q ∉ S_end := by rw [ae_iff]; simp only [not_not]; exact hS_meas0
    filter_upwards [hnot_ae] with q hq hmem
    exact ht_clean_eq_off_end q hmem hq
  have hE_eq : ∀ q ∈ Icc (0 : ℝ) q_ρ, excessSupply M t_clean q = excessSupply M C.t q := by
    intro q hq
    unfold excessSupply; congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae_clean] with u hu hmem
    rw [uIoc_of_le hq.1] at hmem
    rw [hu ⟨hmem.1.le, hmem.2.trans hq.2⟩]
  have hborder_clean : BorderFeasible M q_ρ t_clean := by
    intro q hq
    have h1 := prop3_border_q C q (hq0_eq ▸ hq)
    have h2 : ∫ u in (0 : ℝ)..q, (t_clean u - u) * (1 - u) ^ (M.n - 2) =
        ∫ u in (0 : ℝ)..q, (C.t u - u) * (1 - u) ^ (M.n - 2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hae_clean] with u hu hmem
      rw [uIoc_of_le hq.1] at hmem
      rw [hu ⟨hmem.1.le, hmem.2.trans hq.2⟩]
    linarith
  have hend_clean : ∀ bq ∈ bands_q, excessSupply M t_clean bq.1 = 0 ∧ excessSupply M t_clean bq.2 = 0 := by
    intro bq hbq
    have hin := hbq_in bq hbq
    rw [List.mem_map] at hbq; obtain ⟨b, hb, rfl⟩ := hbq
    have hFe := hF1_end b hb
    have hE := hend_excess b hb
    rw [hE_eq _ ⟨hin.1, hin.2.1.trans hin.2.2⟩, hE_eq _ ⟨hin.1.trans hin.2.1, hin.2.2⟩]
    dsimp only [toQ]
    rw [← hq_of_A b.2 hFe.2, ← hq_of_A b.1 hFe.1]
    exact ⟨hE.2, hE.1⟩
  have hpsi_q : ∀ bq ∈ bands_q,
      MonotoneOn M.psi (Icc (P.P ((M.m : ℝ) * bq.2)) (P.P ((M.m : ℝ) * bq.1))) := by
    intro bq hbq
    rw [List.mem_map] at hbq; obtain ⟨b, hb, rfl⟩ := hbq
    have hbin := hbands_in b hb
    have hb1_a : b.1 ∈ Icc M.a 1 := ⟨(le_max_right _ _).trans hbin.1, hbin.2.1.trans hbin.2.2⟩
    have hb2_a : b.2 ∈ Icc M.a 1 := ⟨(le_max_right _ _).trans (hbin.1.trans hbin.2.1), hbin.2.2⟩
    have hP2 : P.P ((M.m : ℝ) * (toQ b).2) = b.1 := by
      dsimp only [toQ]; rw [mul_div_cancel₀ _ M.m_pos_real.ne', P.hP_left b.1 hb1_a]
    have hP1 : P.P ((M.m : ℝ) * (toQ b).1) = b.2 := by
      dsimp only [toQ]; rw [mul_div_cancel₀ _ M.m_pos_real.ne', P.hP_left b.2 hb2_a]
    rw [hP2, hP1]; exact hpsi b hb
  have hthm := theorem1_interior_pools_cournot M P ρ q_ρ hq_ρ_nn hmq_ρ_le1
    bands_q hbq_in hbq_disj ht_clean_mono ht_clean_off hborder_clean hend_clean hpsi_q
  have hpath_eq : pathRev M P.P ρ q_ρ q_ρ 0 C.t = pathRev M P.P ρ q_ρ q_ρ 0 t_clean := by
    unfold pathRev; congr 2
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hae_clean] with q hq hmem
    rw [uIoc_of_le hq_ρ_nn] at hmem
    rw [hq ⟨hmem.1.le, hmem.2⟩]
  have hrev_dev := (prop3_quantity_path_rev C P).1
  change sellerRev M mech θ 0 = pathRev M P.P ρ C.q0 C.t0 C.ell C.t at hrev_dev
  have hrev_sym := int_sellerRev_symmetric_SPA M P ρ hρ0 hρ1
  dsimp only at hrev_sym
  rw [hrev_dev, hrev_sym, hq0_eq, ht0_eq, hB1.1, hpath_eq]
  linarith [hthm.1, hthm.2]

/-- Helper: for any `r₁ ∈ (ρ, 1]` and `w = cutoffGt M ρ r₁`, the `IsSR` cutoff strategy
`cutoffGtVisit M w` realizes the reserve-increase path `reserveIncreasePath t0` with
`t0 = (1 - M.F w) / M.m`, `q0 = (1 - M.F (max ρ M.a) - t0) / (M.m - 1)`, and `ℓ = 0`. -/
private lemma sellerRev_SPA_cutoffGt_eq_pathRev (M : Market) (P : M.InverseDemand)
    {ρ r₁ : ℝ} (hρ0 : 0 ≤ ρ) (hρr : ρ < r₁) (hr1 : r₁ ≤ 1) :
    let w := cutoffGt M ρ r₁
    let t0 := (1 - M.F w) / (M.m : ℝ)
    let q0 := (1 - M.F (max ρ M.a) - t0) / ((M.m : ℝ) - 1)
    let hr0 : 0 ≤ r₁ := hρ0.trans hρr.le
    let hρ1 : ρ < 1 := hρr.trans_le hr1
    IsSR M (unilateralProfile M (SPA r₁ hr0 hr1) ρ hρ0 hρ1.le) (cutoffGtVisit M w) ∧
    1 - effDist M (cutoffGtVisit M w) 0 (max ρ M.a) = t0 ∧
    1 - FrivOf M (effDist M (cutoffGtVisit M w) 0) (max ρ M.a) = q0 ∧
    sellerRev M (SPA r₁ hr0 hr1) (cutoffGtVisit M w) 0 =
      pathRev M P.P ρ q0 t0 0 (reserveIncreasePath t0) := by
  intro w t0 q0 hr0 hρ1
  have hSR : IsSR M (unilateralProfile M (SPA r₁ hr0 hr1) ρ hρ0 hρ1.le) (cutoffGtVisit M w) :=
    prop1_cutoffGt_isSR M ρ r₁ hρ0 hρr hr1
  have hspec := cutoffGt_spec M ρ r₁ hρr hr1
  have hw1 : w ≤ 1 := hspec.1.2
  have hmax_le_w : max ρ M.a ≤ w := (max_le_max_right M.a hρr.le).trans hspec.1.1
  have hmax_le1 : max ρ M.a ≤ 1 := max_le hρ1.le M.ha1.le
  have hF1_bot : effDist M (cutoffGtVisit M w) 0 (max ρ M.a) = M.A w := by
    rw [effDist_cutoffGtVisit_zero M hw1 hmax_le1, max_eq_right hmax_le_w]
  have ht0_bot : 1 - effDist M (cutoffGtVisit M w) 0 (max ρ M.a) = t0 := by
    rw [hF1_bot]; unfold Market.A; dsimp only [t0]; ring
  have hq0_bot : 1 - FrivOf M (effDist M (cutoffGtVisit M w) 0) (max ρ M.a) = q0 := by
    unfold FrivOf; rw [hF1_bot]; unfold Market.A; dsimp only [t0, q0]
    have hm1 := M.m_sub_one_pos_real.ne'; have hm := M.m_pos_real.ne'; field_simp [hm1, hm]; ring
  refine ⟨hSR, ht0_bot, hq0_bot, ?_⟩
  let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 (SPA r₁ hr0 hr1) (cutoffGtVisit M w) hSR
  have hvh : C.v_hat = C.v_bar :=
    int_v_hat_eq_v_bar_of_rho_le_r M ρ hρ0 hρ1 (SPA r₁ hr0 hr1) (cutoffGtVisit M w) hSR hρr.le
  have hvbar : C.v_bar = max ρ M.a := by
    show max (min r₁ ρ) M.a = max ρ M.a; rw [min_eq_right hρr.le]
  have hB1 := lemmaB1_indifferent C hvh
  have ht0_eq : C.t0 = t0 := by show 1 - effDist M (cutoffGtVisit M w) 0 C.v_bar = t0; rw [hvbar]; exact ht0_bot
  have hq0_eq : C.q0 = q0 := by show 1 - FrivOf M (effDist M (cutoffGtVisit M w) 0) C.v_hat = q0; rw [hvh, hvbar]; exact hq0_bot
  have hFriv_val : ∀ v ∈ Icc (max ρ M.a) 1,
      C.F_riv v = if v ≤ w then FrivGt M w v else M.A v := fun v hv => by
    have hsym := C.hriv_symm (rivalIdx M) (rivalIdx_ne_zero M) v ⟨(le_max_left _ _).trans hv.1, hv.2⟩
    rw [← hsym]
    exact effDist_cutoffGtVisit_rival M hw1 hv.2 (rivalIdx_ne_zero M)
  have hq_at_w : C.q w = t0 := by
    show 1 - C.F_riv w = t0
    rw [hFriv_val w ⟨hmax_le_w, hw1⟩]; simp only [le_rfl, ↓reduceIte, FrivGt_self]; unfold Market.A; dsimp only [t0]; ring
  have hw_mem : w ∈ Icc C.v_hat 1 := ⟨by rw [hvh, hvbar]; exact hmax_le_w, hw1⟩
  have ht_ae : ∀ᵐ q ∂volume, q ∈ Icc (0 : ℝ) q0 → C.t q = reserveIncreasePath t0 q := by
    have hne : ∀ᵐ q ∂volume, q ≠ (0 : ℝ) ∧ q ≠ t0 ∧ q ≠ q0 := by
      have h1 : ∀ᵐ q ∂volume, q ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
      have h2 : ∀ᵐ q ∂volume, q ≠ t0 := by simp [ae_iff, measure_singleton]
      have h3 : ∀ᵐ q ∂volume, q ≠ q0 := by simp [ae_iff, measure_singleton]
      filter_upwards [h1, h2, h3] with q a b c using ⟨a, b, c⟩
    filter_upwards [hne] with q ⟨hq0ne, hqtne, hqqne⟩ hqmem
    have hspec_v := C.vOfQ_spec (hq0_eq ▸ hqmem)
    rcases lt_or_gt_of_ne hqtne with hlt | hgt
    · -- `q < t0 = C.q w` ⇒ `w < C.vOfQ q` ⇒ `C.t q = q = min q t0`
      have hw_lt : w < C.vOfQ q := by
        by_contra hle; push Not at hle
        have hge := C.q_antitoneOn_vhat hspec_v.1 hw_mem hle
        rw [hspec_v.2, hq_at_w] at hge; linarith
      have hv_ge_lo : max ρ M.a ≤ C.vOfQ q := hmax_le_w.trans hw_lt.le
      show C.T (C.vOfQ q) = min q t0
      rw [min_eq_left hlt.le]
      have hF1v : C.F1 (C.vOfQ q) = M.A (C.vOfQ q) := by
        show effDist M (cutoffGtVisit M w) 0 (C.vOfQ q) = M.A (C.vOfQ q)
        rw [effDist_cutoffGtVisit_zero M hw1 hspec_v.1.2, max_eq_left hw_lt.le]
      have hFrv : C.F_riv (C.vOfQ q) = M.A (C.vOfQ q) := by
        rw [hFriv_val _ ⟨hv_ge_lo, hspec_v.1.2⟩]; simp only [not_le.mpr hw_lt, ↓reduceIte]
      have hqeq : 1 - C.F_riv (C.vOfQ q) = q := hspec_v.2
      show 1 - C.F1 (C.vOfQ q) = q; rw [hF1v, ← hFrv]; exact hqeq
    · -- `t0 < q` ⇒ `C.vOfQ q ≤ w` ⇒ `C.t q = t0 = min q t0`
      have hv_le_w : C.vOfQ q ≤ w := by
        by_contra hgtw; push Not at hgtw
        have hle := C.q_antitoneOn_vhat hw_mem hspec_v.1 hgtw.le
        rw [hspec_v.2, hq_at_w] at hle; linarith
      show C.T (C.vOfQ q) = min q t0
      rw [min_eq_right hgt.le]
      show 1 - effDist M (cutoffGtVisit M w) 0 (C.vOfQ q) = t0
      rw [effDist_cutoffGtVisit_zero M hw1 hspec_v.1.2, max_eq_right hv_le_w]
      unfold Market.A; dsimp only [t0]; ring
  have hrev := (prop3_quantity_path_rev C P).1
  change sellerRev M (SPA r₁ hr0 hr1) (cutoffGtVisit M w) 0 = pathRev M P.P ρ C.q0 C.t0 C.ell C.t at hrev
  rw [hrev, hq0_eq, ht0_eq, hB1.1]
  have hq0_nn : 0 ≤ q0 := by rw [← hq0_eq]; exact C.q0_mem_Icc.1
  unfold pathRev; congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ht_ae] with q hq hmem
  rw [uIoc_of_le hq0_nn] at hmem
  rw [hq ⟨hmem.1.le, hmem.2⟩]

/-- **Reserve-Increase Realizability by an Explicit `SPA(r)`**:
For any `0 ≤ ρ < 1` and any target traffic `t0 ∈ [0, (1 - M.F (max ρ M.a)) / M.m]`,
there exists a reserve `r ∈ [ρ, 1]` (unique whenever `0 < t0`) and an explicit `IsSR`
continuation `θ_S` for `(SPA r, SPA ρ^{m-1})` achieving traffic `t0`, rival traffic
`q0 = (1 - M.F (max ρ M.a) - t0) / (M.m - 1)`, and exact revenue
`sellerRev M (SPA r) θ_S 0 = pathRev M P.P ρ q0 t0 0 (reserveIncreasePath t0)`. -/
theorem reserveIncrease_realized_by_SPA (M : Market) (P : M.InverseDemand)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    {t0 : ℝ} (ht0_0 : 0 ≤ t0) (ht0_le : t0 ≤ (1 - M.F (max ρ M.a)) / (M.m : ℝ)) :
    let q0 := (1 - M.F (max ρ M.a) - t0) / ((M.m : ℝ) - 1)
    ∃ (r : ℝ) (hrρ : ρ ≤ r) (hr1 : r ≤ 1) (θ_S : VisitStrategy M),
      let hr0 : 0 ≤ r := hρ0.trans hrρ
      IsSR M (unilateralProfile M (SPA r hr0 hr1) ρ hρ0 hρ1.le) θ_S ∧
      1 - effDist M θ_S 0 (max ρ M.a) = t0 ∧
      1 - FrivOf M (effDist M θ_S 0) (max ρ M.a) = q0 ∧
      sellerRev M (SPA r hr0 hr1) θ_S 0 = pathRev M P.P ρ q0 t0 0 (reserveIncreasePath t0) ∧
      (0 < t0 → ∀ (r' : ℝ) (hr'ρ : ρ ≤ r') (hr'1 : r' ≤ 1) (θ' : VisitStrategy M),
        IsSR M (unilateralProfile M (SPA r' (hρ0.trans hr'ρ) hr'1) ρ hρ0 hρ1.le) θ' →
        1 - effDist M θ' 0 (max ρ M.a) = t0 → r' = r) := by
  intro q0
  set q_ρ := (1 - M.F (max ρ M.a)) / (M.m : ℝ)
  have hmax_mem : max ρ M.a ∈ Icc M.a 1 := ⟨le_max_right _ _, max_le hρ1.le M.ha1.le⟩
  have hmax_lt1 : max ρ M.a < 1 := max_lt hρ1 M.ha1
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  rcases eq_or_lt_of_le ht0_le with ht0_eq | ht0_lt
  · -- Case 1: `t0 = q_ρ`, take `r = ρ` and `θ_S = uniformVisit M`
    have hq0_eq : q0 = q_ρ := by
      dsimp only [q0]; rw [ht0_eq]; dsimp only [q_ρ]; field_simp [hm.ne', hm1.ne']
    have hSR : IsSR M (unilateralProfile M (SPA ρ hρ0 hρ1.le) ρ hρ0 hρ1.le) (uniformVisit M) := by
      have hprof : unilateralProfile M (SPA ρ hρ0 hρ1.le) ρ hρ0 hρ1.le = fun _ => SPA ρ hρ0 hρ1.le := by
        ext j; simp [unilateralProfile]
      rw [hprof]; exact (prop1_symmetric M ρ hρ0 hρ1.le).1
    have hF1_unif : effDist M (uniformVisit M) 0 (max ρ M.a) = M.A (max ρ M.a) :=
      effDist_uniformVisit M 0 hmax_mem.2
    have ht0_unif : 1 - effDist M (uniformVisit M) 0 (max ρ M.a) = t0 := by
      rw [hF1_unif, ht0_eq]; unfold Market.A; dsimp only [q_ρ]; ring
    have hq0_unif : 1 - FrivOf M (effDist M (uniformVisit M) 0) (max ρ M.a) = q0 := by
      unfold FrivOf; rw [hF1_unif, hq0_eq]; unfold Market.A; dsimp only [q_ρ]
      field_simp [hm.ne', hm1.ne']; ring
    have hrev : sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0 =
        pathRev M P.P ρ q0 t0 0 (reserveIncreasePath t0) := by
      have hsym := int_sellerRev_symmetric_SPA M P ρ hρ0 hρ1
      dsimp only at hsym
      rw [hsym, hq0_eq, ht0_eq]
      unfold pathRev; congr 2
      apply intervalIntegral.integral_congr
      intro q hq
      have hq_nn : 0 ≤ q_ρ := div_nonneg (sub_nonneg.mpr (M.F_mem_Icc hmax_mem).2) hm.le
      rw [uIcc_of_le hq_nn] at hq
      dsimp only [reserveIncreasePath, id]; rw [min_eq_left hq.2]
    refine ⟨ρ, le_rfl, hρ1.le, uniformVisit M, hSR, ht0_unif, hq0_unif, hrev, ?_⟩
    intro ht0_pos r' hr'ρ hr'1 θ' hSR' ht0'
    rcases eq_or_lt_of_le hr'ρ with rfl | hlt
    · rfl
    · exfalso
      have hSR_G := prop1_cutoffGt_isSR M ρ r' hρ0 hlt hr'1
      have huniq := prop2_uniqueness M (SPA r' (hρ0.trans hr'ρ) hr'1) ρ hρ0 hρ1.le hSR' hSR_G
      have hF1_eq : effDist M θ' 0 (max ρ M.a) = effDist M (cutoffGtVisit M (cutoffGt M ρ r')) 0 (max ρ M.a) :=
        (huniq.1 (max ρ M.a) ⟨(min_le_right _ _).trans (le_max_left _ _), hmax_mem.2⟩).symm
      have hsp := cutoffGt_spec M ρ r' hlt hr'1
      rw [effDist_cutoffGtVisit_zero M hsp.1.2 hmax_mem.2,
        max_eq_right ((max_le_max_right M.a hr'ρ).trans hsp.1.1)] at hF1_eq
      rcases eq_or_lt_of_le hr'1 with rfl | hr'lt1
      · have hw1 : cutoffGt M ρ 1 = 1 := le_antisymm hsp.1.2 ((le_max_left 1 M.a).trans hsp.1.1)
        rw [hw1, M.A_one] at hF1_eq; linarith
      · have hw_gt : max ρ M.a < cutoffGt M ρ r' := (max_le_max_right M.a hr'ρ).trans_lt (hsp.2.1 hr'lt1)
        have hAlt := M.A_strictMonoOn hmax_mem ⟨(le_max_right _ _).trans hw_gt.le, hsp.1.2⟩ hw_gt
        rw [ht0_eq] at ht0'; unfold Market.A at hAlt hF1_eq; dsimp only [q_ρ] at ht0'; linarith
  · rcases eq_or_lt_of_le ht0_0 with rfl | ht0_pos
    · -- Case 2: `t0 = 0`, take `r = 1` and `θ_S = cutoffGtVisit M 1`
      have hw1 : cutoffGt M ρ 1 = 1 := by
        have h := (cutoffGt_spec M ρ 1 hρ1 le_rfl).1
        exact le_antisymm h.2 ((le_max_left 1 M.a).trans h.1)
      have hG := sellerRev_SPA_cutoffGt_eq_pathRev M P hρ0 hρ1 le_rfl
      dsimp only at hG
      rw [hw1, M.hF_1, sub_self, zero_div] at hG
      exact ⟨1, hρ1.le, le_rfl, cutoffGtVisit M 1, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2,
        fun h => absurd h (lt_irrefl 0)⟩
    · -- Case 3: `0 < t0 < q_ρ`, construct `r` explicitly from `w = P(m * t0)`!
      set w := P.P ((M.m : ℝ) * t0)
      have hmt_pos : 0 < (M.m : ℝ) * t0 := mul_pos hm ht0_pos
      have hmt_lt : (M.m : ℝ) * t0 < 1 - M.F (max ρ M.a) := by
        have := (lt_div_iff₀ hm).mp ht0_lt; linarith
      have hmt_le1 : (M.m : ℝ) * t0 ≤ 1 := by linarith [(M.F_mem_Icc hmax_mem).1]
      have hw_gt_max : max ρ M.a < w := by
        rw [← P.hP_left (max ρ M.a) hmax_mem]
        exact P.hP_strictAnti ⟨hmt_pos.le, hmt_le1⟩
          ⟨sub_nonneg.mpr (M.F_mem_Icc hmax_mem).2, by linarith [(M.F_mem_Icc hmax_mem).1]⟩ hmt_lt
      have hw_lt1 : w < 1 := by
        rw [← P.hP_zero]; exact P.hP_strictAnti (left_mem_Icc.mpr zero_le_one) ⟨hmt_pos.le, hmt_le1⟩ hmt_pos
      have hFw : M.F w = 1 - (M.m : ℝ) * t0 := P.hP_right _ ⟨hmt_pos.le, hmt_le1⟩
      have ht0_of_w : (1 - M.F w) / (M.m : ℝ) = t0 := by rw [hFw]; field_simp [hm.ne']; ring
      have hρ_lt_w : ρ < w := (le_max_left ρ M.a).trans_lt hw_gt_max
      have ha_lt_w : M.a < w := (le_max_right ρ M.a).trans_lt hw_gt_max
      have hAw_pos : 0 < (M.A w) ^ (M.n - 1) := pow_pos (M.A_pos hw_lt1.le) _
      -- Define `r` explicitly so `hGt M ρ r w = 0`!
      let r : ℝ := w - (∫ t in ρ..w, (FrivGt M w t) ^ (M.n - 1)) / (M.A w) ^ (M.n - 1)
      have hint_pos : 0 < ∫ t in ρ..w, (FrivGt M w t) ^ (M.n - 1) := by
        apply intervalIntegral.integral_pos hρ_lt_w
          (((FrivGt_continuousOn_v M w).mono (fun t (ht : t ∈ Icc ρ w) => ht.2.trans hw_lt1.le)).pow _)
          (fun t ht => pow_nonneg (FrivGt_mem_Icc M ht.2 hw_lt1.le).1 _)
        exact ⟨w, right_mem_Icc.mpr hρ_lt_w.le, by dsimp only [Pi.pow_apply]; rw [FrivGt_self]; exact hAw_pos⟩
      have hint_lt : ∫ t in ρ..w, (FrivGt M w t) ^ (M.n - 1) < (w - ρ) * (M.A w) ^ (M.n - 1) := by
        have hdiff : 0 < ∫ t in ρ..w, ((M.A w) ^ (M.n - 1) - (FrivGt M w t) ^ (M.n - 1)) := by
          apply intervalIntegral.integral_pos hρ_lt_w
            (continuousOn_const.sub (((FrivGt_continuousOn_v M w).mono (fun t (ht : t ∈ Icc ρ w) => ht.2.trans hw_lt1.le)).pow _))
          · intro t ht
            have hle : FrivGt M w t ≤ M.A w := by
              unfold FrivGt
              linarith [div_nonneg (sub_nonneg.mpr (M.F_monotoneOn_Iic (ht.2.trans hw_lt1.le) hw_lt1.le ht.2)) hm1.le]
            exact sub_nonneg.mpr (pow_le_pow_left₀ (FrivGt_mem_Icc M ht.2 hw_lt1.le).1 hle _)
          · let mid := (max ρ M.a + w) / 2
            have hmid_gt : max ρ M.a < mid := by dsimp [mid]; linarith
            have hmid_lt : mid < w := by dsimp [mid]; linarith
            refine ⟨mid, ⟨(le_max_left _ _).trans hmid_gt.le, hmid_lt.le⟩, ?_⟩
            have hlt : FrivGt M w mid < M.A w := by
              rw [← FrivGt_self M w]
              exact FrivGt_strictMono_v M ⟨(le_max_right _ _).trans hmid_gt.le, (hmid_lt.trans hw_lt1).le⟩
                ⟨ha_lt_w.le, hw_lt1.le⟩ hmid_lt
            exact sub_pos.mpr (pow_lt_pow_left₀ hlt (FrivGt_mem_Icc M hmid_lt.le hw_lt1.le).1 (by have := M.hn; omega))
        have hint_Fr : IntervalIntegrable (fun t => (FrivGt M w t) ^ (M.n - 1)) volume ρ w :=
          (((FrivGt_continuousOn_v M w).mono (fun t (ht : t ∈ Icc ρ w) => ht.2.trans hw_lt1.le)).pow _).intervalIntegrable_of_Icc hρ_lt_w.le
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint_Fr,
          intervalIntegral.integral_const, smul_eq_mul] at hdiff
        linarith
      have hρ_lt_r : ρ < r := by
        dsimp only [r]
        have : (∫ t in ρ..w, (FrivGt M w t) ^ (M.n - 1)) / (M.A w) ^ (M.n - 1) < w - ρ :=
          (div_lt_iff₀ hAw_pos).mpr hint_lt
        linarith
      have hr_lt_w : r < w := by
        dsimp only [r]; linarith [div_pos hint_pos hAw_pos]
      have hr1 : r ≤ 1 := (hr_lt_w.trans hw_lt1).le
      have hhGt_0 : hGt M ρ r w = 0 := by
        unfold hGt; dsimp only [r]
        have h1 : (w - (w - (∫ t in ρ..w, (FrivGt M w t) ^ (M.n - 1)) / (M.A w) ^ (M.n - 1))) *
            (M.A w) ^ (M.n - 1) = ∫ t in ρ..w, (FrivGt M w t) ^ (M.n - 1) := by
          field_simp [hAw_pos.ne']; ring
        linarith
      have hcut_eq : cutoffGt M ρ r = w :=
        (cutoffGt_unique M ρ r hρ_lt_r hr1 ⟨max_le hr_lt_w.le ha_lt_w.le, hw_lt1.le⟩ hhGt_0).symm
      have hG := sellerRev_SPA_cutoffGt_eq_pathRev M P hρ0 hρ_lt_r hr1
      dsimp only at hG
      rw [hcut_eq, ht0_of_w] at hG
      refine ⟨r, hρ_lt_r.le, hr1, cutoffGtVisit M w, hG.1, hG.2.1, hG.2.2.1, hG.2.2.2, ?_⟩
      intro _ r' hr'ρ hr'1 θ' hSR' ht0'
      rcases eq_or_lt_of_le hr'ρ with rfl | hρ_lt_r'
      · exfalso
        have hprof : unilateralProfile M (SPA ρ hρ0 hρ1.le) ρ hρ0 hρ1.le = fun _ => SPA ρ hρ0 hρ1.le := by
          ext j; simp [unilateralProfile]
        have hSR_u : IsSR M (unilateralProfile M (SPA ρ hρ0 hρ1.le) ρ hρ0 hρ1.le) (uniformVisit M) := by
          rw [hprof]; exact (prop1_symmetric M ρ hρ0 hρ1.le).1
        have huniq := prop2_uniqueness M (SPA ρ hρ0 hρ1.le) ρ hρ0 hρ1.le hSR' hSR_u
        have hF1 := (huniq.1 (max ρ M.a) ⟨(min_le_right _ _).trans (le_max_left _ _), hmax_mem.2⟩).symm
        rw [effDist_uniformVisit M 0 hmax_mem.2] at hF1
        unfold Market.A at hF1; dsimp only [q_ρ] at ht0_lt; linarith
      · have hSR_G' := prop1_cutoffGt_isSR M ρ r' hρ0 hρ_lt_r' hr'1
        have huniq := prop2_uniqueness M (SPA r' (hρ0.trans hr'ρ) hr'1) ρ hρ0 hρ1.le hSR' hSR_G'
        set w' := cutoffGt M ρ r'
        have hsp' := cutoffGt_spec M ρ r' hρ_lt_r' hr'1
        have hF1 := (huniq.1 (max ρ M.a) ⟨(min_le_right _ _).trans (le_max_left _ _), hmax_mem.2⟩).symm
        rw [effDist_cutoffGtVisit_zero M hsp'.1.2 hmax_mem.2,
          max_eq_right ((max_le_max_right M.a hr'ρ).trans hsp'.1.1)] at hF1
        have hAw_eq : M.A w' = M.A w := by
          dsimp only [w']; rw [← hF1]; unfold Market.A; rw [ht0_of_w]; linarith
        have hw'_eq : w' = w := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · linarith [M.A_strictMonoOn ⟨(le_max_right _ _).trans hsp'.1.1, hsp'.1.2⟩ ⟨ha_lt_w.le, hw_lt1.le⟩ hlt]
          · linarith [M.A_strictMonoOn ⟨ha_lt_w.le, hw_lt1.le⟩ ⟨(le_max_right _ _).trans hsp'.1.1, hsp'.1.2⟩ hgt]
        have hhGt'0 : hGt M ρ r' w = 0 := by
          rcases hsp'.2.2 with ⟨_, h0⟩ | ⟨_, hw1'⟩
          · dsimp only [w'] at hw'_eq; rwa [hw'_eq] at h0
          · exfalso; linarith [hw'_eq, hw_lt1]
        have hsub := hGt_sub_r M ρ r r' w
        rw [hhGt_0, hhGt'0, sub_zero] at hsub
        have hrr' : r - r' = 0 := (mul_eq_zero.mp hsub.symm).resolve_right hAw_pos.ne'
        linarith

/-- **End-to-End Corollary 1 (A Smaller Seller Does Not Pool, `IsSR` + `sellerRev` Level)**:
Given ANY hierarchical mechanism `mech` with `ρ ≤ mech.r` (`0 ≤ ρ < 1`), ANY `IsSR` continuation `θ`
in which seller `0` attracts weakly less traffic than rivals (`t0 ≤ q0`), and nondecreasing `M.psi`
on `[max ρ M.a, 1]`, there exists a pure reserve `r ∈ [ρ, 1]` (unique whenever `t0 > 0`) and an
explicit `IsSR` continuation `θ_S` for `(SPA r, SPA ρ^{m-1})` with the SAME `(q0, t0)` such that
`sellerRev M mech θ 0 ≤ sellerRev M (SPA r) θ_S 0`. -/
theorem end_to_end_corollary1_smaller_seller (M : Market) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mech : HierarchicalMech) (hρr : ρ ≤ mech.r)
    (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ)
    (hsmaller : 1 - effDist M θ 0 (max ρ M.a) ≤ 1 - FrivOf M (effDist M θ 0) (max ρ M.a))
    (hpsi : MonotoneOn M.psi (Icc (max ρ M.a) 1)) :
    let t0 := 1 - effDist M θ 0 (max ρ M.a)
    let q0 := 1 - FrivOf M (effDist M θ 0) (max ρ M.a)
    ∃ (r : ℝ) (hrρ : ρ ≤ r) (hr1 : r ≤ 1) (θ_S : VisitStrategy M),
      let hr0 : 0 ≤ r := hρ0.trans hrρ
      IsSR M (unilateralProfile M (SPA r hr0 hr1) ρ hρ0 hρ1.le) θ_S ∧
      1 - effDist M θ_S 0 (max ρ M.a) = t0 ∧
      1 - FrivOf M (effDist M θ_S 0) (max ρ M.a) = q0 ∧
      sellerRev M mech θ 0 ≤ sellerRev M (SPA r hr0 hr1) θ_S 0 ∧
      (0 < t0 → ∀ (r' : ℝ) (hr'ρ : ρ ≤ r') (hr'1 : r' ≤ 1) (θ' : VisitStrategy M),
        IsSR M (unilateralProfile M (SPA r' (hρ0.trans hr'ρ) hr'1) ρ hρ0 hρ1.le) θ' →
        1 - effDist M θ' 0 (max ρ M.a) = t0 → r' = r) := by
  intro t0 q0
  obtain ⟨P⟩ := M.exists_inverseDemand
  let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 mech θ hSR
  have hvh : C.v_hat = C.v_bar := int_v_hat_eq_v_bar_of_rho_le_r M ρ hρ0 hρ1 mech θ hSR hρr
  have hvbar : C.v_bar = max ρ M.a := by show max (min mech.r ρ) M.a = max ρ M.a; rw [min_eq_right hρr]
  have hB1 := lemmaB1_indifferent C hvh
  have ht0_eq : C.t0 = t0 := by show 1 - effDist M θ 0 C.v_bar = t0; rw [hvbar]
  have hq0_eq : C.q0 = q0 := by show 1 - FrivOf M (effDist M θ 0) C.v_hat = q0; rw [hvh, hvbar]
  have hmax_mem : max ρ M.a ∈ Icc M.a 1 := ⟨le_max_right _ _, max_le hρ1.le M.ha1.le⟩
  have hmass : t0 + ((M.m : ℝ) - 1) * q0 = 1 - M.F (max ρ M.a) := by
    dsimp only [t0, q0]; unfold FrivOf; field_simp [M.m_sub_one_pos_real.ne']; ring
  have hq0_formula : q0 = (1 - M.F (max ρ M.a) - t0) / ((M.m : ℝ) - 1) := by
    field_simp [M.m_sub_one_pos_real.ne']; linarith
  have ht0_nn : 0 ≤ t0 := by rw [← ht0_eq]; exact C.t0_mem_Icc.1
  have ht0_le_qρ : t0 ≤ (1 - M.F (max ρ M.a)) / (M.m : ℝ) := by
    have hle : t0 ≤ q0 := hsmaller
    rw [le_div_iff₀ M.m_pos_real]; nlinarith [hle, hmass, M.m_sub_one_pos_real]
  have hq0_nn : 0 ≤ q0 := ht0_nn.trans hsmaller
  have ht_range : ∀ q ∈ Icc (0 : ℝ) q0, C.t q ∈ Icc (0 : ℝ) t0 := fun q hq => by
    rw [← ht0_eq]; exact C.t_mem_Icc (hq0_eq ▸ hq)
  have ht_int : IntervalIntegrable C.t volume 0 q0 :=
    ((C.t_monotoneOn.mono (by rw [hq0_eq])).mono (by rw [uIcc_of_le hq0_nn])).intervalIntegrable
  have hPit_int : IntervalIntegrable (fun q => M.cournotRev P.P (C.t q) q * M.W q) volume 0 q0 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hq0_nn]
    have ht_meas : AEMeasurable C.t (volume.restrict (Icc (0 : ℝ) q0)) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hq0_nn).mp ht_int).aemeasurable
    let Pext : ℝ → ℝ := fun z => P.P (max 0 (min 1 z))
    have hPext_cont : Continuous Pext :=
      P.hP_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    have hz_le1 : t0 + ((M.m : ℝ) - 1) * q0 ≤ 1 := by linarith [(M.F_mem_Icc hmax_mem).1]
    have harg_mem : ∀ q ∈ Icc (0 : ℝ) q0, C.t q + ((M.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := fun q hq =>
      ⟨by nlinarith [(ht_range q hq).1, hq.1, M.m_sub_one_pos_real],
       by nlinarith [(ht_range q hq).2, hq.2, M.m_sub_one_pos_real]⟩
    have hP_meas : AEMeasurable (fun q => P.P (C.t q + ((M.m : ℝ) - 1) * q)) (volume.restrict (Icc (0 : ℝ) q0)) := by
      refine (hPext_cont.measurable.comp_aemeasurable (ht_meas.add (aemeasurable_id.const_mul ((M.m : ℝ) - 1)))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
      have hm := harg_mem q hq
      simp only [Function.comp_apply, Pi.add_apply, id_eq, Pext, min_eq_right hm.2, max_eq_right hm.1]
    have hfun_meas : AEStronglyMeasurable (fun q => M.cournotRev P.P (C.t q) q * M.W q)
        (volume.restrict (Icc (0 : ℝ) q0)) :=
      ((ht_meas.mul hP_meas).mul M.W_continuous.measurable.aemeasurable).aestronglyMeasurable
    have hq0_le1 : q0 ≤ 1 := by
      have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
      have hm1 : (1 : ℝ) ≤ (M.m : ℝ) - 1 := by linarith
      nlinarith
    refine IntegrableOn.of_bound measure_Icc_lt_top hfun_meas (t0 * 1 * ((M.n : ℝ) * ((M.n : ℝ) - 1)))
      (ae_restrict_of_forall_mem measurableSet_Icc (fun q hq => ?_))
    have htq := ht_range q hq; have hPm := P.hP_mem _ (harg_mem q hq)
    have hPnn : 0 ≤ P.P (C.t q + ((M.m : ℝ) - 1) * q) := M.ha0.trans hPm.1
    have hWnn : 0 ≤ M.W q := M.W_nonneg (hq.2.trans hq0_le1)
    have hWle : M.W q ≤ (M.n : ℝ) * ((M.n : ℝ) - 1) := by
      unfold Market.W
      have : (1 - q) ^ (M.n - 2) ≤ 1 := pow_le_one₀ (by linarith [hq.2]) (by linarith [hq.1])
      nlinarith [mul_nonneg M.n_pos_real.le M.n_sub_one_pos_real.le]
    unfold Market.cournotRev; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg htq.1 hPnn) hWnn)]
    exact mul_le_mul (mul_le_mul htq.2 hPm.2 hPnn ht0_nn) hWle hWnn (mul_nonneg ht0_nn zero_le_one)
  have hcor := corollary1_smaller_seller_of_rho M P ρ q0 t0 hρ1 ht0_nn hsmaller hmass.le
    ht_range ht_int hPit_int (hq0_eq ▸ prop3_border_q C) (hq0_eq ▸ ht0_eq ▸ hB1.2) hpsi
  obtain ⟨r, hrρ, hr1, θ_S, hSR_S, ht0_S, hq0_S, hrev_S, huniq⟩ :=
    reserveIncrease_realized_by_SPA M P hρ0 hρ1 ht0_nn ht0_le_qρ
  rw [← hq0_formula] at hq0_S hrev_S
  have hrev_dev := (prop3_quantity_path_rev C P).1
  change sellerRev M mech θ 0 = pathRev M P.P ρ C.q0 C.t0 C.ell C.t at hrev_dev
  rw [hq0_eq, ht0_eq, hB1.1] at hrev_dev
  exact ⟨r, hrρ, hr1, θ_S, hSR_S, ht0_S, hq0_S, by linarith, huniq⟩

/-- **End-to-End Virág's Reserve Game Sufficiency (`end_to_end_virag_reserve_game`)**:
In a covered market (`0 < M.a`), if `0 ≤ M.psi v` everywhere on `[M.a, 1]` (with NO monotonicity
assumption on `M.psi`), then `SPA(ρ*)^m` is an equilibrium of Virág's reserve game: for EVERY
reserve deviation `r₁ ∈ [0, 1]` and EVERY `IsSR` continuation `θ` against rivals at `SPA(ρ*)`,
`sellerRev M (SPA r₁) θ 0 ≤ sellerRev M (SPA ρ*) (uniformVisit M) 0`. -/
theorem end_to_end_virag_reserve_game (M : Market) (ha : 0 < M.a)
    (hpsi_nonneg : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v)
    {r₁ : ℝ} (hr1_0 : 0 ≤ r₁) (hr1_1 : r₁ ≤ 1)
    (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M (SPA r₁ hr1_0 hr1_1) M.rhoStar
      M.rhoStar_nonneg (int_rhoStar_lt_one M).le) θ) :
    sellerRev M (SPA r₁ hr1_0 hr1_1) θ 0 ≤
      sellerRev M (SPA M.rhoStar M.rhoStar_nonneg (int_rhoStar_lt_one M).le) (uniformVisit M) 0 := by
  obtain ⟨P⟩ := M.exists_inverseDemand
  have hρ0 : 0 ≤ M.rhoStar := M.rhoStar_nonneg
  have hρa : M.rhoStar < M.a := M.rhoStar_lt_a ha
  have hρ1 : M.rhoStar < 1 := int_rhoStar_lt_one M
  have hmax_a : max M.rhoStar M.a = M.a := max_eq_right hρa.le
  have hbase : sellerRev M (SPA M.rhoStar hρ0 hρ1.le) (uniformVisit M) 0 = baselineRev M P.P := by
    have hsym := int_sellerRev_symmetric_SPA M P M.rhoStar hρ0 hρ1
    dsimp only at hsym
    rw [hsym, hmax_a, M.hF_a, sub_zero]; rfl
  have hvirag := theorem2_virag_reserve_game M ha P hpsi_nonneg
  rcases lt_trichotomy r₁ M.rhoStar with hlt | rfl | hgt
  · -- Case 1: Reserve cut `r₁ < ρ*`
    set w := cutoffLt M M.rhoStar r₁
    have hSR_L : IsSR M (unilateralProfile M (SPA r₁ hr1_0 hr1_1) M.rhoStar hρ0 hρ1.le) (cutoffLtVisit M w) :=
      prop1_cutoffLt_isSR M M.rhoStar r₁ hr1_0 hlt hρ1.le
    have hpay_eq := (prop2_payoff_unique M (SPA r₁ hr1_0 hr1_1) M.rhoStar hρ0 hρ1.le hSR hSR_L).2.2.2 0
    simp only [unilateralProfile, ite_true] at hpay_eq
    rw [hpay_eq, hbase]
    let C := unilateralContinuation_of_isSR M M.rhoStar hρ0 hρ1 (SPA r₁ hr1_0 hr1_1) (cutoffLtVisit M w) hSR_L
    have hsp := cutoffLt_spec M M.rhoStar r₁ hlt hρ1.le
    have hw1 : w ≤ 1 := hsp.1.2
    have ha_le_w : M.a ≤ w := (le_max_right _ _).trans hsp.1.1
    have hvbar : C.v_bar = M.a := by
      show max (min r₁ M.rhoStar) M.a = M.a
      rw [min_eq_left hlt.le, max_eq_right (hlt.trans hρa).le]
    -- `C.v_hat ≤ w` since `cutoffLtVisit M w` assigns `θ₀ = 1/m < 1` on `(w, 1]` whereas `θ₀ = 1` a.e. on `[v_bar, v_hat]`!
    have hvhat_le_w : C.v_hat ≤ w := by
      by_contra hgtw; push Not at hgtw
      have hsub : Ioo w C.v_hat ⊆ Icc C.v_bar C.v_hat := fun u hu => ⟨hvbar ▸ ha_le_w.trans hu.1.le, hu.2.le⟩
      have hae := ae_mono (Measure.restrict_mono hsub le_rfl) C.hθ_below_vhat
      have hpos_m : volume (Ioo w C.v_hat) ≠ 0 := by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hgtw)).ne'
      have hne : (Ioo w C.v_hat ∩ {u | (cutoffLtVisit M w).θ 0 u = 1}).Nonempty := by
        by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hzero : ∀ᵐ u ∂(volume.restrict (Ioo w C.v_hat)), False := by
          filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with u hu1 hu2
          have : u ∈ (∅ : Set ℝ) := hemp ▸ ⟨hu2, hu1⟩
          exact this
        have h0 : (volume.restrict (Ioo w C.v_hat)) Set.univ = 0 := by
          have hz := ae_iff.mp hzero
          simpa using hz
        rw [Measure.restrict_apply_univ] at h0; exact hpos_m h0
      obtain ⟨u, hu_oo, hu1⟩ := hne
      change (if u < w then (if (0 : Fin M.m) = 0 then (1 : ℝ) else 0) else 1 / (M.m : ℝ)) = 1 at hu1
      simp only [not_lt.mpr hu_oo.1.le, ↓reduceIte] at hu1
      have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
      have hlt1 : (1 : ℝ) / (M.m : ℝ) < 1 := (div_lt_one M.m_pos_real).mpr (by linarith)
      linarith
    have hFriv_w : ∀ v ∈ Icc M.a 1, C.F_riv v = M.A (max v w) := fun v hv => by
      have hsym := C.hriv_symm (rivalIdx M) (rivalIdx_ne_zero M) v ⟨hρa.le.trans hv.1, hv.2⟩
      rw [← hsym]
      exact effDist_cutoffLtVisit_rival M hw1 hv.2 (rivalIdx_ne_zero M)
    have hq0_eq : C.q0 = (1 - M.F w) / (M.m : ℝ) := by
      show 1 - C.F_riv C.v_hat = _
      rw [hFriv_w C.v_hat ⟨hvbar ▸ C.v_bar_le_v_hat, C.hv_hat_mem.2⟩, max_eq_right hvhat_le_w]
      unfold Market.A; ring
    have hq0_mem : C.q0 ∈ Icc (0 : ℝ) (1 / (M.m : ℝ)) := by
      rw [hq0_eq]
      have hFw := M.F_mem_Icc ⟨ha_le_w, hw1⟩
      exact ⟨div_nonneg (by linarith [hFw.2]) M.m_pos_real.le,
             div_le_div_of_nonneg_right (by linarith [hFw.1]) M.m_pos_real.le⟩
    have hmass : C.t0 + ((M.m : ℝ) - 1) * C.q0 = 1 := by
      have hF1a : C.F1 M.a = F1Lt M w M.a := by
        show effDist M (cutoffLtVisit M w) 0 M.a = F1Lt M w M.a
        rw [effDist_cutoffLtVisit_zero M hw1 M.ha1.le]; simp only [ha_le_w, ↓reduceIte]
      have ht0_val : C.t0 = 1 - F1Lt M w M.a := by show 1 - C.F1 C.v_bar = _; rw [hvbar, hF1a]
      rw [ht0_val, hq0_eq]; unfold F1Lt Market.A; rw [M.hF_a]
      field_simp [M.m_pos_real.ne']; ring
    -- For every `q ∈ Ioo 0 C.q0`, `C.t q = q = id q`!
    have ht_id_oo : ∀ q ∈ Ioo (0 : ℝ) C.q0, C.t q = q := by
      intro q hq
      have hspv := C.vOfQ_spec (Ioo_subset_Icc_self hq)
      have hv_a : C.vOfQ q ∈ Icc M.a 1 := ⟨hvbar ▸ C.v_bar_le_v_hat.trans hspv.1.1, hspv.1.2⟩
      have hw_lt : w < C.vOfQ q := by
        by_contra hle; push Not at hle
        have hqv : C.q (C.vOfQ q) = C.q0 := by
          show 1 - C.F_riv (C.vOfQ q) = C.q0
          rw [hFriv_w _ hv_a, max_eq_right hle, hq0_eq]; unfold Market.A; ring
        rw [hspv.2] at hqv; linarith [hq.2]
      have hF1v : C.F1 (C.vOfQ q) = M.A (C.vOfQ q) := by
        show effDist M (cutoffLtVisit M w) 0 (C.vOfQ q) = M.A (C.vOfQ q)
        rw [effDist_cutoffLtVisit_zero M hw1 hv_a.2]; simp only [not_le.mpr hw_lt, ↓reduceIte]
      have hFrv : C.F_riv (C.vOfQ q) = M.A (C.vOfQ q) := by
        rw [hFriv_w _ hv_a, max_eq_left hw_lt.le]
      have hqeq : 1 - C.F_riv (C.vOfQ q) = q := hspv.2
      show 1 - C.F1 (C.vOfQ q) = q; rw [hF1v, ← hFrv]; exact hqeq
    have hae_id : ∀ᵐ q ∂volume, q ∈ uIoc (0 : ℝ) C.q0 → C.t q = id q := by
      have hne : ∀ᵐ q ∂volume, q ≠ C.q0 := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with q hqne hmem
      rw [uIoc_of_le hq0_mem.1] at hmem
      exact ht_id_oo q ⟨hmem.1, lt_of_le_of_ne hmem.2 hqne⟩
    have hE0 : excessSupply M C.t C.q0 = 0 := by
      unfold excessSupply
      have h0 : ∫ u in (0 : ℝ)..C.q0, (C.t u - u) * (1 - u) ^ (M.n - 2) = ∫ _ in (0 : ℝ)..C.q0, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hae_id] with u hu hmem
        rw [hu hmem]; simp
      rw [h0]; simp
    have hrent_raw := (lemmaB1_rent_lower_bound C hρa).2
    rw [hE0, zero_add] at hrent_raw
    have hgap_eq : convexityGap M.n C.q0 C.t0 = cm_convexityGap M.n C.q0 C.t0 := rfl
    rw [hgap_eq] at hrent_raw
    have hrev_eq : sellerRev M (SPA r₁ hr1_0 hr1_1) (cutoffLtVisit M w) 0 =
        pathRev M P.P M.rhoStar C.q0 C.t0 C.ell id := by
      have h1 := (prop3_quantity_path_rev C P).1
      change sellerRev M (SPA r₁ hr1_0 hr1_1) (cutoffLtVisit M w) 0 = pathRev M P.P M.rhoStar C.q0 C.t0 C.ell C.t at h1
      rw [h1]; unfold pathRev; congr 2
      exact intervalIntegral.integral_congr_ae (by filter_upwards [hae_id] with u hu hm; rw [hu hm])
    rw [hrev_eq]
    exact hvirag.2 C.q0 C.t0 C.ell hq0_mem hmass hrent_raw
  · -- Case 2: `r₁ = ρ*`
    have hprof : unilateralProfile M (SPA M.rhoStar hρ0 hρ1.le) M.rhoStar hρ0 hρ1.le =
        fun _ => SPA M.rhoStar hρ0 hρ1.le := by ext j; simp [unilateralProfile]
    have hSR_u : IsSR M (unilateralProfile M (SPA M.rhoStar hρ0 hρ1.le) M.rhoStar hρ0 hρ1.le) (uniformVisit M) := by
      rw [hprof]; exact (prop1_symmetric M M.rhoStar hρ0 hρ1.le).1
    have hpay_eq := (prop2_payoff_unique M (SPA M.rhoStar hρ0 hρ1.le) M.rhoStar hρ0 hρ1.le hSR hSR_u).2.2.2 0
    simp only [unilateralProfile, ite_true] at hpay_eq
    exact le_of_eq hpay_eq
  · -- Case 3: Reserve increase `r₁ > ρ*`
    have hG := sellerRev_SPA_cutoffGt_eq_pathRev M P hρ0 hgt hr1_1
    dsimp only at hG
    have hpay_eq := (prop2_payoff_unique M (SPA r₁ hr1_0 hr1_1) M.rhoStar hρ0 hρ1.le hSR hG.1).2.2.2 0
    simp only [unilateralProfile, ite_true] at hpay_eq
    rw [hpay_eq, hG.2.2.2, hbase, hmax_a, M.hF_a, sub_zero]
    set t0 := (1 - M.F (cutoffGt M M.rhoStar r₁)) / (M.m : ℝ)
    have hsp := cutoffGt_spec M M.rhoStar r₁ hgt hr1_1
    have hFw := M.F_mem_Icc ⟨(le_max_right _ _).trans hsp.1.1, hsp.1.2⟩
    have ht0_mem : t0 ∈ Icc (0 : ℝ) (1 / (M.m : ℝ)) :=
      ⟨div_nonneg (by linarith [hFw.2]) M.m_pos_real.le,
       div_le_div_of_nonneg_right (by linarith [hFw.1]) M.m_pos_real.le⟩
    exact hvirag.1 t0 ht0_mem

/-- **End-to-End Necessity of `ψ₂(a) ≥ 0` in Duopoly (`end_to_end_psi_a_necessary_duopoly`)**:
In a covered duopoly (`m = 2`, `0 < M.a`) with `M.psi M.a < 0`, for EVERY `n ≥ 2` there exists
an explicit higher reserve `r₁ ∈ (M.rhoStar, 1)` and an explicit `IsSR` continuation `θ` against
rivals at `SPA(M.rhoStar)` that strictly raises `sellerRev` above symmetric `SPA(M.rhoStar)^2`. -/
theorem end_to_end_psi_a_necessary_duopoly (M : Market) (ha : 0 < M.a) (hm2 : M.m = 2)
    (hpsi_neg : M.psi M.a < 0) :
    let hρ0 : 0 ≤ M.rhoStar := M.rhoStar_nonneg
    let hρ1 : M.rhoStar ≤ 1 := (int_rhoStar_lt_one M).le
    ∃ (r₁ : ℝ) (hρr : M.rhoStar < r₁) (hr1 : r₁ < 1) (θ : VisitStrategy M),
      IsSR M (unilateralProfile M (SPA r₁ (hρ0.trans hρr.le) hr1.le) M.rhoStar hρ0 hρ1) θ ∧
      sellerRev M (SPA M.rhoStar hρ0 hρ1) (uniformVisit M) 0 <
        sellerRev M (SPA r₁ (hρ0.trans hρr.le) hr1.le) θ 0 := by
  intro hρ0 hρ1
  obtain ⟨P⟩ := M.exists_inverseDemand
  obtain ⟨δ, hδ_pos, hδ⟩ := theorem2_psi_a_necessary_duopoly M hm2 P hpsi_neg
  set t0 := 1 / (M.m : ℝ) - min (δ / 2) (1 / (2 * (M.m : ℝ)))
  have ht0_ioo : t0 ∈ Ioo (1 / (M.m : ℝ) - δ) (1 / (M.m : ℝ)) := by
    have hmpos : (0 : ℝ) < M.m := M.m_pos_real
    have h1 : 0 < min (δ / 2) (1 / (2 * (M.m : ℝ))) := lt_min (by linarith) (by positivity)
    have h2 : min (δ / 2) (1 / (2 * (M.m : ℝ))) ≤ δ / 2 := min_le_left _ _
    exact ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
  obtain ⟨ht0_pos, hgain⟩ := hδ t0 ht0_ioo
  have hρa : M.rhoStar < M.a := M.rhoStar_lt_a ha
  have hmax_a : max M.rhoStar M.a = M.a := max_eq_right hρa.le
  have ht0_le : t0 ≤ (1 - M.F (max M.rhoStar M.a)) / (M.m : ℝ) := by
    rw [hmax_a, M.hF_a, sub_zero]; exact ht0_ioo.2.le
  obtain ⟨r₁, hrρ, hr1, θ_S, hSR, ht0_S, _, hrev_S, _⟩ :=
    reserveIncrease_realized_by_SPA M P hρ0 (int_rhoStar_lt_one M) ht0_pos.le ht0_le
  rw [hmax_a, M.hF_a, sub_zero] at hrev_S
  rw [hmax_a] at ht0_S
  have hbase : sellerRev M (SPA M.rhoStar hρ0 hρ1) (uniformVisit M) 0 = baselineRev M P.P := by
    have hsym := int_sellerRev_symmetric_SPA M P M.rhoStar hρ0 (int_rhoStar_lt_one M)
    dsimp only at hsym; rw [hsym, hmax_a, M.hF_a, sub_zero]; rfl
  have hstrict_rev : sellerRev M (SPA M.rhoStar hρ0 hρ1) (uniformVisit M) 0 <
      sellerRev M (SPA r₁ (hρ0.trans hrρ) hr1) θ_S 0 := by
    rw [hbase, hrev_S]; exact hgain
  have hρ_lt_r1 : M.rhoStar < r₁ := lt_of_le_of_ne hrρ (fun heq => by
    subst heq
    have hprof : unilateralProfile M (SPA M.rhoStar hρ0 hρ1) M.rhoStar hρ0 hρ1 =
        fun _ => SPA M.rhoStar hρ0 hρ1 := by ext j; simp [unilateralProfile]
    have hSR_u : IsSR M (unilateralProfile M (SPA M.rhoStar hρ0 hρ1) M.rhoStar hρ0 hρ1) (uniformVisit M) := by
      rw [hprof]; exact (prop1_symmetric M M.rhoStar hρ0 hρ1).1
    have hpay_eq := (prop2_payoff_unique M (SPA M.rhoStar hρ0 hρ1) M.rhoStar hρ0 hρ1 hSR hSR_u).2.2.2 0
    simp only [unilateralProfile, ite_true] at hpay_eq
    linarith)
  have hr1_lt1 : r₁ < 1 := lt_of_le_of_ne hr1 (fun heq => by
    subst heq
    have hw1 : cutoffGt M M.rhoStar 1 = 1 := by
      have h := (cutoffGt_spec M M.rhoStar 1 (int_rhoStar_lt_one M) le_rfl).1
      exact le_antisymm h.2 ((le_max_left 1 M.a).trans h.1)
    have hSR_1 := prop1_cutoffGt_isSR M M.rhoStar 1 hρ0 (int_rhoStar_lt_one M) le_rfl
    have huniq := prop2_uniqueness M (SPA 1 zero_le_one le_rfl) M.rhoStar hρ0 hρ1 hSR hSR_1
    have hF1 := (huniq.1 M.a ⟨(min_le_right _ _).trans hρa.le, M.ha1.le⟩).symm
    rw [hw1, effDist_cutoffGtVisit_zero M le_rfl M.ha1.le, max_eq_right M.ha1.le, M.A_one] at hF1
    linarith)
  exact ⟨r₁, hρ_lt_r1, hr1_lt1, θ_S, hSR, hstrict_rev⟩

/-- **End-to-End Necessity of `ψ_m(a) ≥ 0` for Large `n` (`end_to_end_psi_a_necessary_large_n`)**:
For ANY covered market `M₀` (`0 < M₀.a`, any `m ≥ 2`) with `M₀.psi M₀.a < 0`, there exists a
threshold `N : ℕ` such that for EVERY `n ≥ max N 2`, in the `n`-buyer market `M_n`, there exists
an explicit higher reserve `r₁ ∈ (M_n.rhoStar, 1)` and an explicit `IsSR` continuation `θ` against
rivals at `SPA(M_n.rhoStar)` that strictly raises `sellerRev` above symmetric `SPA(M_n.rhoStar)^m`. -/
theorem end_to_end_psi_a_necessary_large_n (M₀ : Market) (ha : 0 < M₀.a)
    (hpsi_neg : M₀.psi M₀.a < 0) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 2 ≤ n), N ≤ n →
      let M : Market := { M₀ with n := n, hn := hn }
      let hρ0 : 0 ≤ M.rhoStar := M.rhoStar_nonneg
      let hρ1 : M.rhoStar ≤ 1 := (int_rhoStar_lt_one M).le
      ∃ (r₁ : ℝ) (hρr : M.rhoStar < r₁) (hr1 : r₁ < 1) (θ : VisitStrategy M),
        IsSR M (unilateralProfile M (SPA r₁ (hρ0.trans hρr.le) hr1.le) M.rhoStar hρ0 hρ1) θ ∧
        sellerRev M (SPA M.rhoStar hρ0 hρ1) (uniformVisit M) 0 <
          sellerRev M (SPA r₁ (hρ0.trans hρr.le) hr1.le) θ 0 := by
  obtain ⟨N, hN⟩ := theorem2_psi_a_necessary_large_n M₀.hm (a := M₀.a) hpsi_neg
  refine ⟨N, ?_⟩
  intro n hn hnN M hρ0 hρ1
  obtain ⟨P⟩ := M.exists_inverseDemand
  have hneg : ((M.m : ℝ) - 2) * M.rhoStar + ((M.n : ℝ) - 1) * M.psi M.a < 0 := by
    have h := hN n hnN hn
    have hrho : M.rhoStar = ((n : ℝ) - 1) * M₀.a / (((M₀.m : ℝ) - 1) ^ 2 + ((n : ℝ) - 1)) := rfl
    have hpsi_eq : M.psi M.a = M₀.psi M₀.a := rfl
    rw [hrho, hpsi_eq]; exact h
  obtain ⟨δ, hδ_pos, hδ⟩ := theorem2_psi_a_necessary M P hneg
  set t0 := 1 / (M.m : ℝ) - min (δ / 2) (1 / (2 * (M.m : ℝ)))
  have ht0_ioo : t0 ∈ Ioo (1 / (M.m : ℝ) - δ) (1 / (M.m : ℝ)) := by
    have hmpos : (0 : ℝ) < M.m := M.m_pos_real
    have h1 : 0 < min (δ / 2) (1 / (2 * (M.m : ℝ))) := lt_min (by linarith) (by positivity)
    have h2 : min (δ / 2) (1 / (2 * (M.m : ℝ))) ≤ δ / 2 := min_le_left _ _
    exact ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
  obtain ⟨ht0_pos, hgain⟩ := hδ t0 ht0_ioo
  have hρa : M.rhoStar < M.a := M.rhoStar_lt_a ha
  have hmax_a : max M.rhoStar M.a = M.a := max_eq_right hρa.le
  have ht0_le : t0 ≤ (1 - M.F (max M.rhoStar M.a)) / (M.m : ℝ) := by
    rw [hmax_a, M.hF_a, sub_zero]; exact ht0_ioo.2.le
  obtain ⟨r₁, hrρ, hr1, θ_S, hSR, ht0_S, _, hrev_S, _⟩ :=
    reserveIncrease_realized_by_SPA M P hρ0 (int_rhoStar_lt_one M) ht0_pos.le ht0_le
  rw [hmax_a, M.hF_a, sub_zero] at hrev_S
  rw [hmax_a] at ht0_S
  have hbase : sellerRev M (SPA M.rhoStar hρ0 hρ1) (uniformVisit M) 0 = baselineRev M P.P := by
    have hsym := int_sellerRev_symmetric_SPA M P M.rhoStar hρ0 (int_rhoStar_lt_one M)
    dsimp only at hsym; rw [hsym, hmax_a, M.hF_a, sub_zero]; rfl
  have hstrict_rev : sellerRev M (SPA M.rhoStar hρ0 hρ1) (uniformVisit M) 0 <
      sellerRev M (SPA r₁ (hρ0.trans hrρ) hr1) θ_S 0 := by
    rw [hbase, hrev_S]; exact hgain
  have hρ_lt_r1 : M.rhoStar < r₁ := lt_of_le_of_ne hrρ (fun heq => by
    subst heq
    have hprof : unilateralProfile M (SPA M.rhoStar hρ0 hρ1) M.rhoStar hρ0 hρ1 =
        fun _ => SPA M.rhoStar hρ0 hρ1 := by ext j; simp [unilateralProfile]
    have hSR_u : IsSR M (unilateralProfile M (SPA M.rhoStar hρ0 hρ1) M.rhoStar hρ0 hρ1) (uniformVisit M) := by
      rw [hprof]; exact (prop1_symmetric M M.rhoStar hρ0 hρ1).1
    have hpay_eq := (prop2_payoff_unique M (SPA M.rhoStar hρ0 hρ1) M.rhoStar hρ0 hρ1 hSR hSR_u).2.2.2 0
    simp only [unilateralProfile, ite_true] at hpay_eq
    linarith)
  have hr1_lt1 : r₁ < 1 := lt_of_le_of_ne hr1 (fun heq => by
    subst heq
    have hw1 : cutoffGt M M.rhoStar 1 = 1 := by
      have h := (cutoffGt_spec M M.rhoStar 1 (int_rhoStar_lt_one M) le_rfl).1
      exact le_antisymm h.2 ((le_max_left 1 M.a).trans h.1)
    have hSR_1 := prop1_cutoffGt_isSR M M.rhoStar 1 hρ0 (int_rhoStar_lt_one M) le_rfl
    have huniq := prop2_uniqueness M (SPA 1 zero_le_one le_rfl) M.rhoStar hρ0 hρ1 hSR hSR_1
    have hF1 := (huniq.1 M.a ⟨(min_le_right _ _).trans hρa.le, M.ha1.le⟩).symm
    rw [hw1, effDist_cutoffGtVisit_zero M le_rfl M.ha1.le, max_eq_right M.ha1.le, M.A_one] at hF1
    linarith)
  exact ⟨r₁, hρ_lt_r1, hr1_lt1, θ_S, hSR, hstrict_rev⟩

/-- **End-to-End Proposition C.2(i) (Many-Buyers `sellerRev` Limit)**:
For any fixed market `M₀` with inverse demand `inv`, rival reserve `0 ≤ ρ`, and interior band
`max ρ M₀.a < v₁ < v₄ < 1` with `q_lo = (1 - F v₄) / m`, `q_hi = (1 - F v₁) / m`, the sequence
`D n` realized for every `n ≥ 2` as the exact `sellerRev` gain of `singlePoolMech ρ α_n β_n`
(where `(α_n, β_n) = bandToPool M_n (v₁, v₄)`) with its `IsSR` continuation `θ_n` satisfies
`(D n) / (1 - q_lo)^n → J(q_lo, q_hi)` as `n → ∞`. -/
theorem end_to_end_propC2_many_buyers_limit (M₀ : Market) (inv : M₀.InverseDemand)
    {ρ v₁ v₄ : ℝ} (hρ0 : 0 ≤ ρ) (hu0_lt : max ρ M₀.a < v₁) (hv14 : v₁ < v₄) (hv4_lt1 : v₄ < 1) :
    let q_lo := (1 - M₀.F v₄) / (M₀.m : ℝ)
    let q_hi := (1 - M₀.F v₁) / (M₀.m : ℝ)
    ∃ D : ℕ → ℝ,
      (∀ (n : ℕ) (hn : 2 ≤ n),
        let M : Market := { M₀ with n := n, hn := hn }
        let α := (bandToPool M (v₁, v₄)).1
        let β := (bandToPool M (v₁, v₄)).2
        ∃ (hρα : ρ ≤ α) (hαβ : α < β) (hβ1 : β ≤ 1) (θ : VisitStrategy M),
          IsSR M (unilateralProfile M (singlePoolMech ρ α β hρ0 hρα hαβ hβ1) ρ hρ0
            (hρα.trans (hαβ.le.trans hβ1))) θ ∧
          IsInteriorBand M ρ α β θ v₁ v₄ ∧
          D n = sellerRev M (singlePoolMech ρ α β hρ0 hρα hαβ hβ1) θ 0 -
                sellerRev M (SPA ρ hρ0 (hρα.trans (hαβ.le.trans hβ1))) (uniformVisit M) 0) ∧
      Tendsto (fun n : ℕ => D n / (1 - q_lo) ^ n) atTop
        (nhds (J_secant M₀.m inv.P (invDemandDeriv M₀ inv) q_lo q_hi)) := by
  intro q_lo q_hi
  refine ⟨fun n => singleBandGainOf M₀.m n inv.P q_lo q_hi, ?_, ?_⟩
  · intro n hn M α β
    let inv_n : M.InverseDemand :=
      { P := inv.P, hP_mem := inv.hP_mem, hP_right := inv.hP_right, hP_left := inv.hP_left,
        hP_zero := inv.hP_zero, hP_one := inv.hP_one, hP_cont := inv.hP_cont,
        hP_strictAnti := inv.hP_strictAnti, hP_deriv_open := inv.hP_deriv_open,
        hP_deriv_within := inv.hP_deriv_within }
    obtain ⟨hρα, hαβ, hβ1, θ, _, _, hSR, hband⟩ :=
      lemma1_band_to_pool_sr M hρ0 hu0_lt hv14 hv4_lt1
    have hrev := int_sellerRev_single_band_eq_singleBandGain M inv_n hρ0 hρα hαβ hβ1 hSR hband
    exact ⟨hρα, hαβ, hβ1, θ, hSR, hband, hrev.symm⟩
  · have ha_lt_v1 : M₀.a < v₁ := (le_max_right ρ M₀.a).trans_lt hu0_lt
    have hq_lo_pos : 0 < q_lo := by
      have hF4 : M₀.F v₄ < 1 := by
        rw [← M₀.hF_1]; exact M₀.F_strictMonoOn ⟨(ha_lt_v1.trans hv14).le, hv4_lt1.le⟩
          (right_mem_Icc.mpr M₀.ha1.le) hv4_lt1
      exact div_pos (sub_pos.mpr hF4) M₀.m_pos_real
    have hq_lt : q_lo < q_hi := by
      have hF14 : M₀.F v₁ < M₀.F v₄ :=
        M₀.F_strictMonoOn ⟨ha_lt_v1.le, (hv14.trans hv4_lt1).le⟩ ⟨(ha_lt_v1.trans hv14).le, hv4_lt1.le⟩ hv14
      exact div_lt_div_of_pos_right (by linarith) M₀.m_pos_real
    have hmq_hi : (M₀.m : ℝ) * q_hi < 1 := by
      have hF1_pos : 0 < M₀.F v₁ := by
        rw [← M₀.hF_a]; exact M₀.F_strictMonoOn (left_mem_Icc.mpr M₀.ha1.le)
          ⟨ha_lt_v1.le, (hv14.trans hv4_lt1).le⟩ ha_lt_v1
      dsimp only [q_hi]; rw [mul_div_cancel₀ _ M₀.m_pos_real.ne']; linarith
    exact propC2_many_buyers_limit M₀ inv hq_lo_pos hq_lt hmq_hi

/-- **End-to-End Small-Numbers `sup_mbar_infinite` (`end_to_end_sup_mbar_infinite`)**:
For every `m ≥ 2`, `0 ≤ a < 1`, and tail exponent `0 < α < 1 / (2 X̄(m) - 1)`, there exists a
smooth truncated Pareto market `M₀ : SmoothMarket` (`M₀.m = m`, `M₀.a = a`, `E(a) = (α+1)/(2α) > X̄(m)`,
`¬ MonotoneOn ψ_m [a, 1]`) and an interior point `v ∈ (a, 1)` with `X̄(m) < E(v)` such that for
EVERY `n ≥ 2` and EVERY rival reserve `ρ ∈ [0, a]`:
1. Every sufficiently narrow pool `(ρ, [(α_p, β_p)])` containing `v` strictly raises `sellerRev`
   in EVERY `IsSR` continuation (via `end_to_end_theorem3_small_pools`), AND
2. There exists an explicit interior pool `(ρ, [(α_p, β_p)])` with `a < α_p < β_p < 1` and an
   explicit `IsSR` continuation `θ` achieving `sellerRev_sym < sellerRev_dev`. -/
theorem end_to_end_sup_mbar_infinite (m : ℕ) (hm : 2 ≤ m)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 1 / (2 * Xbar m - 1)) :
    ∃ (M₀ : SmoothMarket) (v : ℝ),
      M₀.m = m ∧ M₀.a = a ∧
      curvatureE M₀ a = (α + 1) / (2 * α) ∧
      Xbar m < curvatureE M₀ a ∧
      ¬ MonotoneOn M₀.toMarket.psi (Icc a 1) ∧
      v ∈ Ioo a 1 ∧ Xbar m < curvatureE M₀ v ∧
      ∀ (n : ℕ) (hn : 2 ≤ n) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρa : ρ ≤ a),
        let M : SmoothMarket := { M₀ with n := n, hn := hn }
        let hρ1 : ρ ≤ 1 := hρa.trans ha1.le
        (∃ η > 0, ∀ (α_p β_p : ℝ) (hlo : a < α_p) (hαv : α_p < v) (hvβ : v < β_p) (hβ1 : β_p < 1),
          β_p - α_p < η →
          ∀ (θ : VisitStrategy M.toMarket),
            IsSR M.toMarket (unilateralProfile M.toMarket
              (singlePoolMech ρ α_p β_p hρ0 (hρa.trans hlo.le) (hαv.trans hvβ) hβ1.le) ρ hρ0 hρ1) θ →
            sellerRev M.toMarket (SPA ρ hρ0 hρ1) (uniformVisit M.toMarket) 0 <
              sellerRev M.toMarket (singlePoolMech ρ α_p β_p hρ0 (hρa.trans hlo.le) (hαv.trans hvβ) hβ1.le) θ 0) ∧
        (∃ (α_p β_p : ℝ) (hρα : ρ ≤ α_p) (hαβ : α_p < β_p) (hβ1 : β_p ≤ 1) (θ : VisitStrategy M.toMarket),
          a < α_p ∧ β_p < 1 ∧
          IsSR M.toMarket (unilateralProfile M.toMarket
            (singlePoolMech ρ α_p β_p hρ0 hρα hαβ hβ1) ρ hρ0 hρ1) θ ∧
          sellerRev M.toMarket (SPA ρ hρ0 hρ1) (uniformVisit M.toMarket) 0 <
            sellerRev M.toMarket (singlePoolMech ρ α_p β_p hρ0 hρα hαβ hβ1) θ 0) := by
  obtain ⟨M₀, hMm, _, hMa, hEa, hEa_gt, ⟨δ, hδ_pos, hδ⟩, hnot_mono⟩ :=
    sup_mbar_infinite m 2 hm le_rfl ha0 ha1 hα_pos hα_lt
  set v := (a + min 1 (a + δ)) / 2
  have hv_gt_a : a < v := by
    have : a < min 1 (a + δ) := lt_min ha1 (by linarith)
    dsimp [v]; linarith
  have hv_lt_min : v < min 1 (a + δ) := by
    have : a < min 1 (a + δ) := lt_min ha1 (by linarith)
    dsimp [v]; linarith
  have hv_lt1 : v < 1 := hv_lt_min.trans_le (min_le_left _ _)
  have hEv_gt : Xbar m < curvatureE M₀ v := hδ v ⟨hv_gt_a, hv_lt_min⟩
  refine ⟨M₀, v, hMm, hMa, hEa, hEa_gt, hnot_mono, ⟨hv_gt_a, hv_lt1⟩, hEv_gt, ?_⟩
  intro n hn ρ hρ0 hρa M hρ1
  have hMa' : M.a = a := hMa
  have hMm' : M.m = m := hMm
  have hmax_eq : max ρ M.a = a := by rw [hMa', max_eq_right hρa]
  have hv_lo : max ρ M.a < v := hmax_eq.symm ▸ hv_gt_a
  have hEv_gt' : Xbar M.m < curvatureE M v := by
    have hE_eq : curvatureE M v = curvatureE M₀ v := rfl
    rw [hMm', hE_eq]; exact hEv_gt
  constructor
  · -- (1) Universal narrow-pool profitability directly from `end_to_end_theorem3_small_pools`
    obtain ⟨η, hη_pos, hη⟩ := (end_to_end_theorem3_small_pools M hρ0 hv_lo hv_lt1).2 hEv_gt'
    refine ⟨η, hη_pos, fun α_p β_p hlo hαv hvβ hβ1 hβα θ hSR => ?_⟩
    exact hη α_p β_p (hmax_eq.symm ▸ hlo) hαv hvβ hβ1 hβα θ hSR
  · -- (2) Explicit profitable narrow-pool witness via `lemma1_band_to_pool_sr` + `propC1_small_pool_expansion`
    obtain ⟨inv⟩ := M.toMarket.exists_inverseDemand
    have hv_oo : v ∈ Ioo M.a 1 := ⟨hMa'.symm ▸ hv_gt_a, hv_lt1⟩
    set q := (1 - M.F v) / (M.m : ℝ)
    set P' := invDemandDeriv M.toMarket inv
    set P'' := invDemandDeriv2 M inv
    set Cval := 2 * d_tt_Pi M.m P' P'' q q + d_tq_Pi M.m P' P'' q q
    set coeff := ((M.n : ℝ) * ((M.n : ℝ) - 1) / 24) * Cval
    have hC_pos : 0 < Cval := (propC1_curvature_sign M inv hv_oo).2.2.mpr hEv_gt'
    have hCW_pos : (0 : ℝ) < (M.n : ℝ) * ((M.n : ℝ) - 1) / 24 := by
      have hn2 : (2 : ℝ) ≤ M.n := by exact_mod_cast M.hn
      nlinarith
    have hcoeff_pos : 0 < coeff := mul_pos hCW_pos hC_pos
    have hmpos : (0 : ℝ) < M.m := M.toMarket.m_pos_real
    have hAv_pos : 0 < 1 - q := by
      have hFv_pos : 0 < M.F v := by
        rw [← M.hF_a]; exact M.toMarket.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) (Ioo_subset_Icc_self hv_oo) hv_oo.1
      have h1 : q < 1 / (M.m : ℝ) := div_lt_div_of_pos_right (by linarith) hmpos
      have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
      have h2 : 1 / (M.m : ℝ) < 1 := (div_lt_one hmpos).mpr (by linarith)
      linarith
    set ε := coeff * ((1 - q) / 2) ^ (M.n - 2) / 2
    have hε_pos : 0 < ε := by positivity
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := propC1_small_pool_expansion M inv hv_oo ε hε_pos
    set δq := min δ₁ ((1 - q) / 2)
    have hδq_pos : 0 < δq := lt_min hδ₁_pos (by linarith)
    have hF_cont : ContinuousAt M.F v := M.toMarket.F_continuousOn.continuousAt (Icc_mem_nhds hv_oo.1 hv_oo.2)
    obtain ⟨ηF, hηF_pos, hηF⟩ := Metric.continuousAt_iff.mp hF_cont (δq * (M.m : ℝ)) (mul_pos hδq_pos hmpos)
    set r_v := min (min (v - a) (1 - v)) ηF / 2
    have hr_v_pos : 0 < r_v := by positivity
    set v₁ := v - r_v
    set v₄ := v + r_v
    have hv1_gt_a : a < v₁ := by
      have : r_v ≤ (v - a) / 2 := by dsimp [r_v]; linarith [min_le_left (min (v - a) (1 - v)) ηF, min_le_left (v - a) (1 - v)]
      dsimp [v₁]; linarith
    have hv4_lt1 : v₄ < 1 := by
      have : r_v ≤ (1 - v) / 2 := by dsimp [r_v]; linarith [min_le_left (min (v - a) (1 - v)) ηF, min_le_right (v - a) (1 - v)]
      dsimp [v₄]; linarith
    have hv14 : v₁ < v₄ := by dsimp [v₁, v₄]; linarith
    have hu0_lt : max ρ M.a < v₁ := hmax_eq.symm ▸ hv1_gt_a
    obtain ⟨hρα, hαβ, hβ1, θ, hv1_lt_α, hβ_lt_v4, hSR, hband⟩ :=
      lemma1_band_to_pool_sr M.toMarket hρ0 hu0_lt hv14 hv4_lt1
    set α_p := (bandToPool M.toMarket (v₁, v₄)).1
    set β_p := (bandToPool M.toMarket (v₁, v₄)).2
    have hrev := int_sellerRev_single_band_eq_singleBandGain M.toMarket inv hρ0 hρα hαβ hβ1 hSR hband
    set q_lo := (1 - M.F v₄) / (M.m : ℝ)
    set q_hi := (1 - M.F v₁) / (M.m : ℝ)
    have hv1_a : M.a ≤ v₁ := hMa'.symm ▸ hv1_gt_a.le
    have hF14 : M.F v₁ < M.F v₄ :=
      M.toMarket.F_strictMonoOn ⟨hv1_a, (hv14.trans hv4_lt1).le⟩ ⟨hv1_a.trans hv14.le, hv4_lt1.le⟩ hv14
    have hq_lt : q_lo < q_hi := div_lt_div_of_pos_right (by linarith) hmpos
    have hrv_lt_ηF : r_v < ηF := by
      have : r_v ≤ ηF / 2 := by dsimp [r_v]; linarith [min_le_right (min (v - a) (1 - v)) ηF]
      linarith
    have hlo_d : |q_lo - q| < δq := by
      have h1 : |M.F v₄ - M.F v| < δq * (M.m : ℝ) := by
        simpa [Real.dist_eq] using hηF (show dist v₄ v < ηF by
          rw [Real.dist_eq]; dsimp [v₄]; rw [add_sub_cancel_left, abs_of_pos hr_v_pos]; exact hrv_lt_ηF)
      have heq : q_lo - q = -(M.F v₄ - M.F v) / (M.m : ℝ) := by dsimp [q_lo, q]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hmpos, div_lt_iff₀ hmpos]; exact h1
    have hhi_d : |q_hi - q| < δq := by
      have h1 : |M.F v₁ - M.F v| < δq * (M.m : ℝ) := by
        simpa [Real.dist_eq] using hηF (show dist v₁ v < ηF by
          rw [Real.dist_eq]; dsimp [v₁]; rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr_v_pos]; exact hrv_lt_ηF)
      have heq : q_hi - q = -(M.F v₁ - M.F v) / (M.m : ℝ) := by dsimp [q_hi, q]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hmpos, div_lt_iff₀ hmpos]; exact h1
    have hexp := hδ₁ q_lo q_hi hq_lt (hlo_d.trans_le (min_le_left _ _)) (hhi_d.trans_le (min_le_left _ _))
    have h1qlo : (1 - q) / 2 ≤ 1 - q_lo := by
      have := (abs_lt.mp (hlo_d.trans_le (min_le_right _ _))).2; linarith
    have hpow : ((1 - q) / 2) ^ (M.n - 2) ≤ (1 - q_lo) ^ (M.n - 2) :=
      pow_le_pow_left₀ (by linarith) h1qlo _
    have hd3 : 0 < (q_hi - q_lo) ^ 3 := pow_pos (by linarith) 3
    have hlow : -(ε * (q_hi - q_lo) ^ 3) ≤
        singleBandGain M.toMarket inv.P q_lo q_hi - coeff * (1 - q_lo) ^ (M.n - 2) * (q_hi - q_lo) ^ 3 :=
      (abs_le.mp hexp).1
    have hlead : 0 < coeff * (1 - q_lo) ^ (M.n - 2) - ε := by
      have h1 : coeff * ((1 - q) / 2) ^ (M.n - 2) ≤ coeff * (1 - q_lo) ^ (M.n - 2) :=
        mul_le_mul_of_nonneg_left hpow hcoeff_pos.le
      have h2 : coeff * ((1 - q) / 2) ^ (M.n - 2) - ε = ε := by dsimp only [ε]; ring
      linarith
    have hgain_pos : 0 < singleBandGain M.toMarket inv.P q_lo q_hi := by
      have h1 : 0 < (coeff * (1 - q_lo) ^ (M.n - 2) - ε) * (q_hi - q_lo) ^ 3 := mul_pos hlead hd3
      linarith [hlow, h1]
    have hrev_lt : sellerRev M.toMarket (SPA ρ hρ0 hρ1) (uniformVisit M.toMarket) 0 <
        sellerRev M.toMarket (singlePoolMech ρ α_p β_p hρ0 hρα hαβ hβ1) θ 0 :=
      sub_pos.mp (hrev.symm ▸ hgain_pos)
    exact ⟨α_p, β_p, hρα, hαβ, hβ1, θ, hv1_gt_a.trans hv1_lt_α, hβ_lt_v4.trans hv4_lt1, hSR, hrev_lt⟩

end EndToEndMainBridges

end AuctionCompetition
