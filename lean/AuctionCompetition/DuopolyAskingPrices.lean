import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Cournot
import AuctionCompetition.CoveredMarkets
import AuctionCompetition.BindingReserves
import AuctionCompetition.Integration
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Sequences

/-!
# Duopoly Asking Prices, Welfare, No-Withholding Failure, and Unconditional Impossibility

End-to-end `IsSR` + `sellerRev` formalization of five major main-paper and supplementary results:
1. **Top-Reserve Boundary Complete & Full Asymmetric Coordinates**
   (`theorem4_rho_one_all_r1`, `theorem4_asym_coords_full`).
2. **Distributional and Welfare Effects of Asking Prices**
   (`asking_price_welfare_and_surplus`, Lemma R2.1 / Main Paper Sec. 5.1 & App. B).
3. **Virág (2007) No-Withholding Second-Order Failure & Covered-Market Contrast**
   (`prop_nowithhold_a0`, `prop_nowithhold_unif_m2n2`, `prop_nowithhold_covered_contrast`).
4. **Finite-`n` Impossibility of Asymmetric Slack-Reserve SPAs in Covered Duopoly**
   (`cor_asym_slack_zero`, Prop. R5.2 / Cor. R5.3).
5. **Unconditional Large-`n` Duopoly SPA Impossibility**
   (`prop_dRH_exact`, `thm_duopoly_compact`, `thm_duopoly_uncond_part1`,
    `thm_duopoly_uncond_part2`, Prop. S1.1 / Thm. S1.4 / Thm. R1.4).
-/

open MeasureTheory Set Filter Topology Asymptotics

namespace AuctionCompetition

/-! ### Shared Definitions and Basic Bridges -/

lemma seller0_eq_zero (M : Market) : seller0 M = (0 : Fin M.m) :=
  Fin.ext rfl

lemma rivalIdx_ne_seller0 (M : Market) : rivalIdx M ≠ seller0 M := by
  rw [seller0_eq_zero]; exact rivalIdx_ne_zero M

lemma duopoly_eq_rivalIdx {M : Market} (hm : M.m = 2) {j : Fin M.m} (hj : j ≠ seller0 M) :
    j = rivalIdx M := by
  apply Fin.ext
  have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
  have hjm : j.1 < 2 := by rw [← hm]; exact j.2
  change j.1 = 1
  omega

/-- Aggregate expected buyer surplus `BS = n * ∫_a^1 (∑_j θ_j(v) s_j(v)) f(v) dv`. -/
noncomputable def aggBuyerSurplus (M : Market) (mechs : Fin M.m → HierarchicalMech)
    (θ : VisitStrategy M) : ℝ :=
  (M.n : ℝ) * ∫ v in M.a..1,
    (∑ j : Fin M.m, θ.θ j v * surplus M (mechs j) (effDist M θ j) v) * M.f v

/-- Total expected welfare `W = ∑_j n * ∫_a^1 v * x_j(v) * θ_j(v) * f(v) dv`. -/
noncomputable def totalWelfare (M : Market) (mechs : Fin M.m → HierarchicalMech)
    (θ : VisitStrategy M) : ℝ :=
  ∑ j : Fin M.m, (M.n : ℝ) * ∫ v in M.a..1,
    v * alloc M (mechs j) (effDist M θ j) v * θ.θ j v * M.f v

/-- A mechanism profile `prof` has a strictly profitable unilateral deviation in `HierarchicalMech`
(i.e. is not an equilibrium of `Γ`). -/
def HasProfitableDeviation (M : Market) (prof : Fin M.m → HierarchicalMech) : Prop :=
  ∃ (j₀ : Fin M.m) (mech_dev : HierarchicalMech) (θ_base θ_dev : VisitStrategy M),
    IsSR M prof θ_base ∧
    IsSR M (fun j => if j = j₀ then mech_dev else prof j) θ_dev ∧
    sellerRev M (prof j₀) θ_base j₀ < sellerRev M mech_dev θ_dev j₀

/-- Duopoly pure-SPA profile `(SPA(r_L), SPA(r_H))` with seller 0 at `r_L` and rival at `r_H`. -/
def duopolySPAProfile (M : Market) (r_L r_H : ℝ)
    (hrL0 : 0 ≤ r_L) (hrL1 : r_L ≤ 1) (hrH0 : 0 ≤ r_H) (hrH1 : r_H ≤ 1) :
    Fin M.m → HierarchicalMech :=
  fun j => if j = seller0 M then SPA r_L hrL0 hrL1 else SPA r_H hrH0 hrH1

/-! ### Section 1: Theorem 4 Top-Reserve Boundary Complete & Full Asymmetric Coordinates -/

section Section1

/-- **Theorem 4 Top-Reserve Boundary Complete (`ρ = 1`, all `r₁ ∈ [0, 1)`)**:
Extends `theorem3_rho_one_fails` (which required `M.a < r₁`) to EVERY `r₁ ∈ [0, 1)`,
including slack reserves `r₁ ∈ [0, M.a]`. At `ρ = 1`, symmetric `SPA(1)^m` earns zero revenue,
while deviating to any `SPA(r₁)` (`r₁ ∈ [0, 1)`) induces `exclVisit M` as SR and earns strictly
positive revenue (since `n ≥ 2` and `f > 0` on `[a, 1]` yields strictly positive expected
second-highest valuation). -/
theorem theorem4_rho_one_all_r1 (M : Market) {r₁ : ℝ} (hr1_0 : 0 ≤ r₁) (hr1_1 : r₁ < 1) :
    let prof : Fin M.m → HierarchicalMech := fun j =>
      if j = seller0 M then SPA r₁ hr1_0 hr1_1.le else SPA 1 zero_le_one le_rfl
    sellerRev M (SPA 1 zero_le_one le_rfl) (unifVisit M) (seller0 M) = 0 ∧
    IsSR M prof (exclVisit M) ∧
    0 < sellerRev M (SPA r₁ hr1_0 hr1_1.le) (exclVisit M) (seller0 M) := by
  by_cases hr1_a : M.a < r₁
  · exact theorem3_rho_one_fails M hr1_a hr1_1
  · push Not at hr1_a
    intro prof
    -- Reuse zero-revenue at ρ = 1 from `theorem3_rho_one_fails` at midpoint `(M.a + 1) / 2`
    have hmid_a : M.a < (M.a + 1) / 2 := by linarith [M.ha1]
    have hmid_1 : (M.a + 1) / 2 < 1 := by linarith [M.ha1]
    have hR1_zero : sellerRev M (SPA 1 zero_le_one le_rfl) (unifVisit M) (seller0 M) = 0 :=
      (theorem3_rho_one_fails M hmid_a hmid_1).1
    -- Compute `effDist M (exclVisit M) (seller0 M) v = M.F v` for all `v ∈ [0, 1]`
    have hF0_excl : ∀ v ∈ Icc (0 : ℝ) 1, effDist M (exclVisit M) (seller0 M) v = M.F v := by
      intro v hv
      unfold effDist exclVisit; dsimp
      simp only [one_mul]
      by_cases hva : v ≤ M.a
      · have hi1 : IntervalIntegrable M.f volume v M.a :=
          (intervalIntegrable_congr_Ioo hva (g := fun _ => (0 : ℝ)) (fun u hu => M.hf_below u hu.2)).mpr
            intervalIntegrable_const
        have hi2 : IntervalIntegrable M.f volume M.a 1 :=
          (M.hf_cont.mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral_congr_Ioo hva (g := fun _ => (0 : ℝ)) (fun u hu => M.hf_below u hu.2),
          intervalIntegral.integral_zero, zero_add,
          ← M.F_sub_eq_integral le_rfl M.ha1.le le_rfl, M.hF_1, M.hF_a, M.hF_below v hva]
        ring
      · push Not at hva
        rw [← M.F_sub_eq_integral hva.le hv.2 le_rfl, M.hF_1]; ring
    have hs_riv_zero : ∀ (j : Fin M.m), j ≠ seller0 M → ∀ v ∈ Icc (0 : ℝ) 1,
        surplus M (SPA 1 zero_le_one le_rfl) (effDist M (exclVisit M) j) v = 0 := by
      intro j _ v hv
      unfold surplus
      rw [intervalIntegral_congr_Ioo hv.1 (g := fun _ => (0 : ℝ)) (fun u hu => by
        unfold alloc SPA; dsimp; simp [lt_of_lt_of_le hu.2 hv.2])]
      simp
    -- Compute `surplus` at seller 0 for `v ∈ [M.a, 1]`
    have hs_0_excl : ∀ v ∈ Icc M.a 1,
        surplus M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) (seller0 M)) v =
          ∫ u in M.a..v, M.F u ^ (M.n - 1) := by
      intro v hv
      unfold surplus
      have ha_zero : ∀ u ∈ Ioo (0 : ℝ) M.a,
          alloc M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) (seller0 M)) u = 0 := by
        intro u hu
        unfold alloc SPA; dsimp
        split_ifs with hlt
        · rfl
        · rw [hF0_excl u ⟨hu.1.le, le_trans hu.2.le M.ha1.le⟩, M.hF_below u hu.2.le,
            zero_pow M.n_sub_one_ne_zero]
      have ha_pos : ∀ u ∈ Ioo M.a v,
          alloc M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) (seller0 M)) u =
            M.F u ^ (M.n - 1) := by
        intro u hu
        unfold alloc SPA; dsimp
        have hnot : ¬u < r₁ := not_lt.mpr (le_trans hr1_a hu.1.le)
        simp only [hnot, ↓reduceIte]
        rw [hF0_excl u ⟨le_trans M.ha0 hu.1.le, le_trans hu.2.le hv.2⟩]
      have hi0 : IntervalIntegrable (alloc M (SPA r₁ hr1_0 hr1_1.le)
          (effDist M (exclVisit M) (seller0 M))) volume 0 M.a :=
        (intervalIntegrable_congr_Ioo M.ha0 ha_zero).mpr intervalIntegrable_const
      have hcontF : ContinuousOn (fun u => M.F u ^ (M.n - 1)) (Icc M.a v) :=
        (M.F_continuousOn.mono (Icc_subset_Icc le_rfl hv.2)).pow _
      have hi1 : IntervalIntegrable (alloc M (SPA r₁ hr1_0 hr1_1.le)
          (effDist M (exclVisit M) (seller0 M))) volume M.a v :=
        (intervalIntegrable_congr_Ioo hv.1 ha_pos).mpr
          (hcontF.mono (by rw [uIcc_of_le hv.1])).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi0 hi1,
        intervalIntegral_congr_Ioo M.ha0 ha_zero, intervalIntegral.integral_zero, zero_add]
      exact intervalIntegral_congr_Ioo hv.1 ha_pos
    -- Sequential rationality of `exclVisit M`
    have hSR : IsSR M prof (exclVisit M) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
      have hj0 : j = seller0 M := by
        by_contra hne
        have : (exclVisit M).θ j v = 0 := by simp [exclVisit, hne]
        linarith
      subst hj0
      by_cases hk0 : k = seller0 M
      · subst hk0; exact le_rfl
      · have hp0 : prof (seller0 M) = SPA r₁ hr1_0 hr1_1.le := by simp [prof]
        have hpk : prof k = SPA 1 zero_le_one le_rfl := by simp [prof, hk0]
        rw [hp0, hpk, hs_riv_zero k hk0 v ⟨le_trans M.ha0 hv.1, hv.2⟩, hs_0_excl v hv]
        exact intervalIntegral.integral_nonneg hv.1
          (fun u hu => pow_nonneg (M.F_mem_Icc ⟨hu.1, le_trans hu.2 hv.2⟩).1 _)
    -- Strictly positive revenue via `v F(v)^(n-1) - ∫_a^v F(u)^(n-1) du > 0` on `(a, 1)`
    have hR0_pos : 0 < sellerRev M (SPA r₁ hr1_0 hr1_1.le) (exclVisit M) (seller0 M) := by
      unfold sellerRev
      apply mul_pos M.n_pos_real
      let g : ℝ → ℝ := fun v => (v * M.F v ^ (M.n - 1) - ∫ u in M.a..v, M.F u ^ (M.n - 1)) * M.f v
      have hcontF : ContinuousOn (fun u => M.F u ^ (M.n - 1)) (Icc M.a 1) :=
        M.F_continuousOn.pow _
      have hcont_g : ContinuousOn g (Icc M.a 1) :=
        ((continuousOn_id.mul hcontF).sub (continuousOn_primitive_Icc M.ha1.le hcontF)).mul M.hf_cont
      have hcongr : ∀ v ∈ Ioo M.a 1,
          payment M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) (seller0 M)) v *
            (exclVisit M).θ (seller0 M) v * M.f v = g v := by
        intro v hv
        unfold payment
        have hall : alloc M (SPA r₁ hr1_0 hr1_1.le) (effDist M (exclVisit M) (seller0 M)) v =
            M.F v ^ (M.n - 1) := by
          unfold alloc SPA; dsimp
          have hnot : ¬v < r₁ := not_lt.mpr (le_trans hr1_a hv.1.le)
          simp only [hnot, ↓reduceIte]
          rw [hF0_excl v ⟨le_trans M.ha0 hv.1.le, hv.2.le⟩]
        rw [hall, hs_0_excl v (Ioo_subset_Icc_self hv)]
        dsimp [exclVisit, g]; simp
      rw [intervalIntegral_congr_Ioo M.ha1.le hcongr]
      have hpay_pos : ∀ v ∈ Ioo M.a 1, 0 < g v := by
        intro v hv
        dsimp [g]
        apply mul_pos _ (M.hf_pos v (Ioo_subset_Icc_self hv))
        have hconst : ∫ _ in M.a..v, M.F v ^ (M.n - 1) = (v - M.a) * M.F v ^ (M.n - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hdiff_pos : 0 < ∫ u in M.a..v, (M.F v ^ (M.n - 1) - M.F u ^ (M.n - 1)) := by
          apply intervalIntegral.integral_pos hv.1
            (continuousOn_const.sub (hcontF.mono (Icc_subset_Icc le_rfl hv.2.le)))
          · intro u hu
            exact sub_nonneg.mpr (pow_le_pow_left₀
              (M.F_mem_Icc ⟨hu.1.le, le_trans hu.2 hv.2.le⟩).1
              (M.F_strictMonoOn.monotoneOn ⟨hu.1.le, le_trans hu.2 hv.2.le⟩ (Ioo_subset_Icc_self hv) hu.2) _)
          · let u0 := (M.a + v) / 2
            have hu0_a : M.a < u0 := by dsimp [u0]; linarith [hv.1]
            have hu0_v : u0 < v := by dsimp [u0]; linarith [hv.1]
            refine ⟨u0, ⟨hu0_a.le, hu0_v.le⟩, sub_pos.mpr ?_⟩
            exact pow_lt_pow_left₀
              (M.F_strictMonoOn ⟨hu0_a.le, le_trans hu0_v.le hv.2.le⟩ (Ioo_subset_Icc_self hv) hu0_v)
              (M.F_mem_Icc ⟨hu0_a.le, le_trans hu0_v.le hv.2.le⟩).1 M.n_sub_one_ne_zero
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hcontF.mono (by rw [uIcc_of_le hv.1.le]; exact Icc_subset_Icc le_rfl hv.2.le)).intervalIntegrable),
          hconst] at hdiff_pos
        have haF_nn : 0 ≤ M.a * M.F v ^ (M.n - 1) :=
          mul_nonneg M.ha0 (pow_nonneg (M.F_mem_Icc (Ioo_subset_Icc_self hv)).1 _)
        linarith
      apply intervalIntegral.integral_pos M.ha1 hcont_g
      · intro v hv
        rcases eq_or_lt_of_le hv.2 with rfl | hlt
        · have hconst : ∫ _ in M.a..1, M.F 1 ^ (M.n - 1) = (1 - M.a) * M.F 1 ^ (M.n - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          have hle : ∫ u in M.a..1, M.F u ^ (M.n - 1) ≤ (1 - M.a) * M.F 1 ^ (M.n - 1) := by
            rw [← hconst]
            exact intervalIntegral.integral_mono_on M.ha1.le
              ((hcontF.mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable)
              intervalIntegrable_const (fun u hu => pow_le_pow_left₀ (M.F_mem_Icc hu).1
                (M.F_strictMonoOn.monotoneOn hu (right_mem_Icc.mpr M.ha1.le) hu.2) _)
          have hf1 := (M.hf_pos 1 (right_mem_Icc.mpr M.ha1.le)).le
          have haF_nn : 0 ≤ M.a * M.F 1 ^ (M.n - 1) :=
            mul_nonneg M.ha0 (pow_nonneg (M.F_mem_Icc (right_mem_Icc.mpr M.ha1.le)).1 _)
          dsimp [g]; nlinarith
        · exact (hpay_pos v ⟨hv.1, hlt⟩).le
      · exact ⟨(M.a + 1) / 2, ⟨hmid_a.le, hmid_1.le⟩, hpay_pos _ ⟨hmid_a, hmid_1⟩⟩
    exact ⟨hR1_zero, hSR, hR0_pos⟩

/-- **Full Asymmetric Duopoly Coordinates Wrapper (`theorem4_asym_coords_full`)**:
Wrapper around `theorem4_asymmetric_duopoly_fails` explicitly exporting the complete
coordinate ordering `max (r_L n) M.a < asymV0 < r_H n` and `asymVhat < asymW < asymBeta`
alongside `IsSR` and strictly positive revenue gain in its top-level conjunction. -/
theorem theorem4_asym_coords_full (M : Market) (hm : M.m = 2)
    {r_L r_H : ℕ → ℝ} {rL rH : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (haH : M.a < rH) (hrH1 : rH < 1)
    (hL_lim : Tendsto r_L atTop (nhds rL)) (hH_lim : Tendsto r_H atTop (nhds rH))
    (hL_nn : ∀ᶠ n in atTop, 0 ≤ r_L n) (hpsi1 : M.psi1 rH < 0) :
    ∃ u > 0, ∀ᶠ n : ℕ in atTop,
      let Mn := M.br_atN n
      max (r_L n) M.a < asymV0 M r_L r_H u n ∧
      asymV0 M r_L r_H u n < r_H n ∧
      asymVhat M r_L r_H u n < asymW M r_L r_H n ∧
      asymW M r_L r_H n < asymBeta M r_L r_H u n ∧
      IsSR Mn (fun j => if j = seller0 Mn then br_spa (r_L n) else br_spa (r_H n))
        (asymBaseVisit Mn (asymW M r_L r_H n)) ∧
      IsSR Mn (fun j => if j = seller0 Mn then asymDevMech M r_L r_H u n else br_spa (r_H n))
        (asymDevVisit Mn r_L r_H u n) ∧
      sellerRev Mn (br_spa (r_L n)) (asymBaseVisit Mn (asymW M r_L r_H n)) (seller0 Mn) <
        sellerRev Mn (asymDevMech M r_L r_H u n) (asymDevVisit Mn r_L r_H u n) (seller0 Mn) := by
  obtain ⟨u, hu, huγ, hfeas, hlim_pos⟩ := br_exists_good_u M hpsi1
  have hsr := theorem4_deviation_sr M hm hrL0 hrLH haH hrH1 hL_lim hH_lim hL_nn hu huγ hfeas
  have hrev := theorem4_revenue_limit M hm hrL0 hrLH haH hrH1 hL_lim hH_lim hL_nn hu huγ hfeas
  have hdev := br_dev_coords_asym M hm hrL0 hrLH haH hrH1 hL_lim hH_lim hL_nn hu huγ hfeas
  have hcut := theorem4_cutoff_asymptotics M hm hrL0 hrLH haH hrH1 hL_lim hH_lim hL_nn
  have hAn_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < 1 - asymQw M r_L r_H n := by
    have hF_w : Tendsto (fun n => M.F (asymW M r_L r_H n)) atTop (nhds (M.F rH)) :=
      (M.F_continuousOn.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hcut.2.1
    have hAn_lim : Tendsto (fun n => 1 - asymQw M r_L r_H n) atTop (nhds (1 - (1 - M.F rH) / 2)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds.sub hF_w).div_const 2)
    have hFH_pos : 0 < M.F rH := by
      rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨haH.le, hrH1.le⟩ haH
    exact hAn_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < 1 - (1 - M.F rH) / 2))
  have hrL_lt_v0 : ∀ᶠ n : ℕ in atTop, r_L n < asymV0 M r_L r_H u n := by
    have hsub := (hdev.2.1.sub hL_lim).eventually (Ioi_mem_nhds (sub_pos.mpr hrLH))
    filter_upwards [hsub] with n hn; linarith
  refine ⟨u, hu, ?_⟩
  filter_upwards [hsr, hrev.eventually (Ioi_mem_nhds hlim_pos), hAn_pos_ev, hdev.1, hrL_lt_v0]
    with n hsrn hgt hAnpos hdn hLv0
  have hpos_pow : 0 < (1 - asymQw M r_L r_H n) ^ n := pow_pos hAnpos n
  have hdiff := (div_pos_iff_of_pos_right hpos_pow).mp hgt
  refine ⟨max_lt hLv0 hdn.1, hdn.2.1, hdn.2.2.2.1,
    lt_trans hdn.2.2.2.2.1 hdn.2.2.2.2.2.1, hsrn.1, hsrn.2, by linarith⟩

end Section1

/-! ### Section 2: Distributional and Welfare Effects of Asking Prices (Lemma R2.1) -/

section Section2

/-- Peak-gain threshold `v_m ∈ (ρ, v₁)` where `A(v_m) = 1 - q₀` under the asking-price deviation. -/
noncomputable def askingVm (M : Market) (ρ e : ℝ) : ℝ :=
  M.invF (M.F ρ + (M.m : ℝ) * (qRho M ρ - askingQ0 M ρ e))

private lemma askingVm_spec (M : Market) {ρ : ℝ} (hρa : M.a ≤ ρ) (hρ1 : ρ < 1)
    {e : ℝ} (he0 : 0 < e) (heq : e < qRho M ρ) :
    ρ < askingVm M ρ e ∧ askingVm M ρ e < askingV1 M ρ e ∧
    M.A (askingVm M ρ e) = 1 - askingQ0 M ρ e := by
  have hc := asking_coords M hρa hρ1 he0 heq
  have hys := askingY_spec M hρa hρ1 he0 heq
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hq_diff : qRho M ρ - askingQ0 M ρ e = (e - askingY M ρ e) / ((M.m : ℝ) - 1) := by
    unfold askingQ0; ring
  have hq_pos : 0 < qRho M ρ - askingQ0 M ρ e := by linarith [hc.2.2.1]
  have hmq_lt_e : (M.m : ℝ) * (qRho M ρ - askingQ0 M ρ e) < e := by
    rw [hq_diff]
    have hy_gt : e / (M.m : ℝ) < askingY M ρ e := hys.1.1
    have hmy_gt : e < (M.m : ℝ) * askingY M ρ e := (div_lt_iff₀ hm).mp hy_gt |> fun h => by linarith
    rw [mul_div_assoc', div_lt_iff₀ hm1]
    nlinarith
  have hFρ_mem := M.F_mem_Icc ⟨hρa, hρ1.le⟩
  have hFe_lt1 : M.F ρ + e < 1 := by
    have : M.F (askingV1 M ρ e) < 1 := by
      rw [← M.hF_1]
      exact M.F_strictMonoOn ⟨le_trans hρa hc.2.2.2.2.2.1.le, le_trans hc.2.2.2.2.2.2.1.le hc.2.2.2.2.2.2.2.1.le⟩
        (right_mem_Icc.mpr M.ha1.le) (lt_trans hc.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1)
    rwa [hc.2.2.2.2.2.2.2.2.1] at this
  have harg_mem : M.F ρ + (M.m : ℝ) * (qRho M ρ - askingQ0 M ρ e) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hFρ_mem.1, hq_pos], by linarith⟩
  have hFvm : M.F (askingVm M ρ e) = M.F ρ + (M.m : ℝ) * (qRho M ρ - askingQ0 M ρ e) :=
    M.F_invF harg_mem.1 harg_mem.2
  have hρ_lt_vm : ρ < askingVm M ρ e := by
    unfold askingVm
    have h := M.invF_strictMonoOn hFρ_mem harg_mem (by nlinarith [hq_pos])
    rwa [M.invF_F ⟨hρa, hρ1.le⟩] at h
  have hvm_lt_v1 : askingVm M ρ e < askingV1 M ρ e := by
    unfold askingVm askingV1
    exact M.invF_strictMonoOn harg_mem ⟨by linarith [hFρ_mem.1], hFe_lt1.le⟩ (by linarith)
  have hAvm : M.A (askingVm M ρ e) = 1 - askingQ0 M ρ e := by
    unfold Market.A qRho at *
    rw [hFvm]
    field_simp [hm.ne']
    ring
  exact ⟨hρ_lt_vm, hvm_lt_v1, hAvm⟩

/-- Algebraic linearization of `x^k - y^k` around `A₀`:
`|x^k - y^k - k * A₀^(k - 1) * (x - y)| ≤ k * (k - 1) * |x - y| * max |x - A₀| |y - A₀|`
for `x, y, A₀ ∈ [0, 1]`. -/
private lemma pow_diff_linear_bound (k : ℕ) (hk : 1 ≤ k) {A₀ x y : ℝ}
    (hA0 : A₀ ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |x ^ k - y ^ k - (k : ℝ) * A₀ ^ (k - 1) * (x - y)| ≤
      (k : ℝ) * ((k : ℝ) - 1) * |x - y| * max |x - A₀| |y - A₀| := by
  have hgeom : x ^ k - y ^ k = (x - y) * ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i) := by
    have := geom_sum₂_mul x y k
    rw [mul_comm] at this
    exact this.symm
  have hsumA : (k : ℝ) * A₀ ^ (k - 1) = ∑ i ∈ Finset.range k, A₀ ^ i * A₀ ^ (k - 1 - i) := by
    have hterm : ∀ i ∈ Finset.range k, A₀ ^ i * A₀ ^ (k - 1 - i) = A₀ ^ (k - 1) := by
      intro i hi; rw [Finset.mem_range] at hi
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrew : x ^ k - y ^ k - (k : ℝ) * A₀ ^ (k - 1) * (x - y) =
      (x - y) * ∑ i ∈ Finset.range k, (x ^ i * y ^ (k - 1 - i) - A₀ ^ i * A₀ ^ (k - 1 - i)) := by
    rw [hgeom, hsumA, Finset.sum_sub_distrib]; ring
  rw [hrew, abs_mul]
  set M := max |x - A₀| |y - A₀|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hpow_lip : ∀ (m : ℕ) {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      |u ^ m - v ^ m| ≤ (m : ℝ) * |u - v| := by
    intro m u v hu hv
    induction m with
    | zero => simp
    | succ d ih =>
      have hsplit : u ^ (d + 1) - v ^ (d + 1) = (u - v) * u ^ d + v * (u ^ d - v ^ d) := by ring
      rw [hsplit]
      calc |(u - v) * u ^ d + v * (u ^ d - v ^ d)|
          ≤ |(u - v) * u ^ d| + |v * (u ^ d - v ^ d)| := abs_add_le _ _
        _ = |u - v| * |u ^ d| + |v| * |u ^ d - v ^ d| := by rw [abs_mul, abs_mul]
        _ ≤ |u - v| * 1 + 1 * ((d : ℝ) * |u - v|) := by
            have hu_d : |u ^ d| ≤ 1 := by
              rw [abs_of_nonneg (pow_nonneg hu.1 d)]; exact pow_le_one₀ hu.1 hu.2
            have hv_1 : |v| ≤ 1 := by rw [abs_of_nonneg hv.1]; exact hv.2
            gcongr
        _ = ((d + 1 : ℕ) : ℝ) * |u - v| := by push_cast; ring
  have hterm_le : ∀ i ∈ Finset.range k,
      |x ^ i * y ^ (k - 1 - i) - A₀ ^ i * A₀ ^ (k - 1 - i)| ≤ ((k : ℝ) - 1) * M := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hsplit : x ^ i * y ^ (k - 1 - i) - A₀ ^ i * A₀ ^ (k - 1 - i) =
        (x ^ i - A₀ ^ i) * y ^ (k - 1 - i) + A₀ ^ i * (y ^ (k - 1 - i) - A₀ ^ (k - 1 - i)) := by ring
    rw [hsplit]
    have hy_pow : |y ^ (k - 1 - i)| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hy.1 _)]; exact pow_le_one₀ hy.1 hy.2
    have hA_pow : |A₀ ^ i| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hA0.1 _)]; exact pow_le_one₀ hA0.1 hA0.2
    have hsum_idx : (i : ℝ) + ((k - 1 - i : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : i + (k - 1 - i) = k - 1 := by omega
      have hcast : ((i + (k - 1 - i) : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_add, Nat.cast_sub hk, Nat.cast_one] at hcast
      exact hcast
    calc |(x ^ i - A₀ ^ i) * y ^ (k - 1 - i) + A₀ ^ i * (y ^ (k - 1 - i) - A₀ ^ (k - 1 - i))|
        ≤ |(x ^ i - A₀ ^ i) * y ^ (k - 1 - i)| + |A₀ ^ i * (y ^ (k - 1 - i) - A₀ ^ (k - 1 - i))| :=
          abs_add_le _ _
      _ = |x ^ i - A₀ ^ i| * |y ^ (k - 1 - i)| + |A₀ ^ i| * |y ^ (k - 1 - i) - A₀ ^ (k - 1 - i)| := by
          rw [abs_mul, abs_mul]
      _ ≤ ((i : ℝ) * |x - A₀|) * 1 + 1 * (((k - 1 - i : ℕ) : ℝ) * |y - A₀|) := by
          gcongr
          · exact hpow_lip i hx hA0
          · exact hpow_lip (k - 1 - i) hy hA0
      _ = (i : ℝ) * |x - A₀| + ((k - 1 - i : ℕ) : ℝ) * |y - A₀| := by ring
      _ ≤ (i : ℝ) * M + ((k - 1 - i : ℕ) : ℝ) * M := by
          have h1 : |x - A₀| ≤ M := le_max_left _ _
          have h2 : |y - A₀| ≤ M := le_max_right _ _
          gcongr
      _ = ((k : ℝ) - 1) * M := by rw [← add_mul, hsum_idx]
  have hsum_le : |∑ i ∈ Finset.range k, (x ^ i * y ^ (k - 1 - i) - A₀ ^ i * A₀ ^ (k - 1 - i))| ≤
      (k : ℝ) * (((k : ℝ) - 1) * M) := by
    calc _ ≤ ∑ i ∈ Finset.range k, |x ^ i * y ^ (k - 1 - i) - A₀ ^ i * A₀ ^ (k - 1 - i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range k, (((k : ℝ) - 1) * M) := Finset.sum_le_sum hterm_le
      _ = (k : ℝ) * (((k : ℝ) - 1) * M) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc |x - y| * |∑ i ∈ Finset.range k, (x ^ i * y ^ (k - 1 - i) - A₀ ^ i * A₀ ^ (k - 1 - i))|
      ≤ |x - y| * ((k : ℝ) * (((k : ℝ) - 1) * M)) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (k : ℝ) * ((k : ℝ) - 1) * |x - y| * M := by ring

/-- Exact weighted `f`-integral of `g(u) - A(u)` on `[ρ, v₂]`. -/
private lemma asking_weighted_f_integral (M : Market) {ρ : ℝ} (hρa : M.a ≤ ρ) (hρ1 : ρ < 1)
    {e : ℝ} (he : e ∈ Ioo (0 : ℝ) (qRho M ρ)) :
    (∫ u in ρ..askingV1 M ρ e, ((1 - askingQ0 M ρ e) - M.A u) * M.f u) +
    (∫ u in askingV1 M ρ e..askingV2 M ρ e, (askingFriv M ρ e u - M.A u) * M.f u) =
    -((M.m : ℝ) - 1) / (8 * (M.m : ℝ)) * e ^ 2 -
      (e / ((M.m : ℝ) - 1)) * (askingY M ρ e - (((M.m : ℝ) + 1) / (2 * (M.m : ℝ))) * e) -
      ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) *
        (askingY M ρ e - (((M.m : ℝ) + 1) / (2 * (M.m : ℝ))) * e) ^ 2 -
      (e / 2) * (askingY M ρ e - (((M.m : ℝ) + 1) / (2 * (M.m : ℝ))) * e) := by
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hc := asking_coords M hρa hρ1 he.1 he.2
  rcases hc with ⟨_, _, _, _, _, hρv1, hv1v2, hv21, hFv1, hFv2, _, _, _, _, _, _⟩
  set v₁ := askingV1 M ρ e
  set v₂ := askingV2 M ρ e
  set y := askingY M ρ e
  have hI1 : ∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u) * M.f u =
      e * (e - y) / ((M.m : ℝ) - 1) - e ^ 2 / (2 * (M.m : ℝ)) := by
    have hderiv : ∀ u ∈ Ioo ρ v₁,
        HasDerivAt (fun x => ((e - y) / ((M.m : ℝ) - 1)) * (M.F x - M.F ρ) -
            (M.F x - M.F ρ) ^ 2 / (2 * (M.m : ℝ)))
          (((1 - askingQ0 M ρ e) - M.A u) * M.f u) u := by
      intro u hu
      have hu_open : u ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt hρa hu.1, lt_trans hu.2 (lt_trans hv1v2 hv21)⟩
      have hFd : HasDerivAt (fun x => M.F x - M.F ρ) (M.f u) u :=
        (M.hF_deriv_open u hu_open).sub_const _
      have h1 := hFd.const_mul ((e - y) / ((M.m : ℝ) - 1))
      have h2 := (hFd.pow 2).div_const (2 * (M.m : ℝ))
      convert h1.sub h2 using 1
      unfold askingQ0 Market.A qRho; dsimp [y]
      field_simp [hm.ne', hm1.ne']; ring
    have hcont_P : ContinuousOn (fun x => ((e - y) / ((M.m : ℝ) - 1)) * (M.F x - M.F ρ) -
        (M.F x - M.F ρ) ^ 2 / (2 * (M.m : ℝ))) (Icc ρ v₁) := by
      have hF := M.F_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))
      fun_prop
    have hcont_g : ContinuousOn (fun u => ((1 - askingQ0 M ρ e) - M.A u) * M.f u) (Icc ρ v₁) := by
      have hA := M.A_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))
      have hf := M.hf_cont.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρv1.le hcont_P hderiv
      (hcont_g.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable, hFv1]
    ring
  have hI2 : ∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u) * M.f u =
      -((M.m : ℝ) * y - e) ^ 2 / (2 * (M.m : ℝ) * ((M.m : ℝ) - 1)) := by
    have hderiv : ∀ u ∈ Ioo v₁ v₂,
        HasDerivAt (fun x => (M.F x - M.F v₂) ^ 2 / (2 * (M.m : ℝ) * ((M.m : ℝ) - 1)))
          ((askingFriv M ρ e u - M.A u) * M.f u) u := by
      intro u hu
      have hu_open : u ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt (le_trans hρa hρv1.le) hu.1, lt_trans hu.2 hv21⟩
      have hFd : HasDerivAt (fun x => M.F x - M.F v₂) (M.f u) u :=
        (M.hF_deriv_open u hu_open).sub_const _
      have h := (hFd.pow 2).div_const (2 * (M.m : ℝ) * ((M.m : ℝ) - 1))
      convert h using 1
      unfold askingFriv askingQ1 Market.A qRho
      rw [show askingV2 M ρ e = v₂ from rfl, hFv2]
      field_simp [hm.ne', hm1.ne']; ring
    have hcont_P : ContinuousOn (fun x => (M.F x - M.F v₂) ^ 2 / (2 * (M.m : ℝ) * ((M.m : ℝ) - 1))) (Icc v₁ v₂) := by
      have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      fun_prop
    have hcont_g : ContinuousOn (fun u => (askingFriv M ρ e u - M.A u) * M.f u) (Icc v₁ v₂) := by
      have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      have hA := M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      have hf := M.hf_cont.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      unfold askingFriv; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv1v2.le hcont_P hderiv
      (hcont_g.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable, hFv1, hFv2]
    field_simp [hm.ne', hm1.ne']; ring
  rw [hI1, hI2]
  field_simp [hm.ne', hm1.ne']; ring

/-- Pointwise linearization bound for `s_dev(v₂) - s_eq(v₂)` against `cpow / f(ρ) * I_f`. -/
private lemma asking_high_surplus_drop_lin_bound (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) {fmin η_f e : ℝ} (hfmin : 0 < fmin)
    (hf_lo : ∀ v ∈ Icc M.a 1, fmin ≤ M.f v) (hf_hi : ∃ fmax, ∀ v ∈ Icc M.a 1, M.f v ≤ fmax)
    (hη_f_pos : 0 < η_f) (he : e ∈ Ioo (0 : ℝ) (qRho M ρ))
    (hf_ratio : ∀ u ∈ Icc ρ (askingV2 M ρ e), |1 - M.f u / M.f ρ| ≤ η_f) :
    let cpow := ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2)
    let I_f := (∫ u in ρ..askingV1 M ρ e, ((1 - askingQ0 M ρ e) - M.A u) * M.f u) +
        (∫ u in askingV1 M ρ e..askingV2 M ρ e, (askingFriv M ρ e u - M.A u) * M.f u)
    |(surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) (askingV2 M ρ e) -
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) (askingV2 M ρ e)) -
      (cpow / M.f ρ) * I_f| ≤
      ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * ((M.m : ℝ) / fmin) * e ^ 3 +
      cpow * η_f * ((M.m : ℝ) / fmin) * e ^ 2 := by
  intro cpow I_f
  obtain ⟨fmax, hf_hi'⟩ := hf_hi
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hfρ : 0 < M.f ρ := M.hf_pos ρ ⟨hρa, hρ1.le⟩
  have hAρ_eq : 1 - qRho M ρ = M.A ρ := by unfold Market.A qRho; ring
  have hAρ_mem : 1 - qRho M ρ ∈ Icc (0 : ℝ) 1 := by
    rw [hAρ_eq]; have h := M.br_A_mem_Icc ⟨hρa, hρ1.le⟩
    exact ⟨(M.br_A_pos ⟨hρa, hρ1.le⟩).le, h.2⟩
  have hc := asking_coords M hρa hρ1 he.1 he.2
  rcases hc with ⟨hq1_pos, hq1_lt_q0, hq0_lt_qr, _, _, hρv1, hv1v2, hv21, hFv1, hFv2, _, hFriv1, hFriv2, _, _, _⟩
  set v₁ := askingV1 M ρ e
  set v₂ := askingV2 M ρ e
  set y := askingY M ρ e
  have hys := askingY_spec M hρa hρ1 he.1 he.2
  have hye : y < e := hys.1.2
  have hρv2 : ρ < v₂ := lt_trans hρv1 hv1v2
  have hv2_sub_ρ : v₂ - ρ ≤ (M.m : ℝ) * e / fmin := by
    have hlip := (M.F_lipschitz_bounds ⟨hρa, hρ1.le⟩ ⟨le_trans hρa hρv2.le, hv21.le⟩ hρv2.le hf_lo hf_hi').1
    rw [hFv2] at hlip
    have h1 : fmin * (v₂ - ρ) ≤ (M.m : ℝ) * y := by linarith only [hlip]
    have h2 : (M.m : ℝ) * y ≤ (M.m : ℝ) * e := by nlinarith only [hm, hye]
    exact (le_div_iff₀' hfmin).mpr (by linarith only [h1, h2])
  have hA_cont : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc ρ v₂) :=
    (M.A_continuousOn.mono (Icc_subset_Icc hρa hv21.le)).pow _
  have hFriv_cont : ContinuousOn (fun u => askingFriv M ρ e u ^ (M.n - 1)) (Icc v₁ v₂) := by
    have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
    unfold askingFriv; fun_prop
  have hs_diff :
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v₂ -
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v₂ =
      (∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) ^ (M.n - 1) - M.A u ^ (M.n - 1))) +
      (∫ u in v₁..v₂, (askingFriv M ρ e u ^ (M.n - 1) - M.A u ^ (M.n - 1))) := by
    rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he.1 he.2 (rivalIdx_ne_seller0 M)
          (le_trans hρ0.le hρv2.le) hv21.le,
        surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M) (le_trans hρ0.le hρv2.le) hv21.le]
    have h1 : ¬v₂ ≤ ρ := not_le.mpr hρv2
    have h2 : ¬v₂ ≤ askingV1 M ρ e := not_le.mpr hv1v2
    have h3 : v₂ ≤ askingV2 M ρ e := le_rfl
    simp only [h1, h2, h3, ↓reduceIte]
    have hsplitA : ∫ u in ρ..v₂, M.A u ^ (M.n - 1) =
        (∫ u in ρ..v₁, M.A u ^ (M.n - 1)) + ∫ u in v₁..v₂, M.A u ^ (M.n - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hA_cont.mono (by rw [uIcc_of_le hρv1.le]; exact Icc_subset_Icc le_rfl hv1v2.le)).intervalIntegrable)
        ((hA_cont.mono (by rw [uIcc_of_le hv1v2.le]; exact Icc_subset_Icc hρv1.le le_rfl)).intervalIntegrable)).symm
    rw [hsplitA]
    have hc1 : (v₁ - ρ) * askingBarX M ρ e = ∫ _ in ρ..v₁, (1 - askingQ0 M ρ e) ^ (M.n - 1) ∂volume := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; rfl
    rw [hc1,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((hA_cont.mono (by rw [uIcc_of_le hρv1.le]; exact Icc_subset_Icc le_rfl hv1v2.le)).intervalIntegrable),
      intervalIntegral.integral_sub
        ((hFriv_cont.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable)
        ((hA_cont.mono (by rw [uIcc_of_le hv1v2.le]; exact Icc_subset_Icc hρv1.le le_rfl)).intervalIntegrable)]
    ring
  have hA_diff_le : ∀ u ∈ Icc ρ v₂, |M.A u - (1 - qRho M ρ)| ≤ e ∧ M.A u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have hu_mem : u ∈ Icc M.a 1 := ⟨le_trans hρa hu.1, le_trans hu.2 hv21.le⟩
    have hAm := M.br_A_mem_Icc hu_mem
    refine ⟨?_, ⟨(M.br_A_pos hu_mem).le, hAm.2⟩⟩
    have hFu_ge : M.F ρ ≤ M.F u := M.F_strictMonoOn.monotoneOn ⟨hρa, hρ1.le⟩ hu_mem hu.1
    have hFu_le : M.F u ≤ M.F v₂ := M.F_strictMonoOn.monotoneOn hu_mem ⟨le_trans hρa hρv2.le, hv21.le⟩ hu.2
    have hsub : M.A u - (1 - qRho M ρ) = (M.F u - M.F ρ) / (M.m : ℝ) := by
      unfold Market.A qRho; ring
    rw [hsub, abs_of_nonneg (div_nonneg (by linarith only [hFu_ge]) hm.le), div_le_iff₀ hm]
    rw [hFv2] at hFu_le
    nlinarith only [hFu_le, hm, hye]
  have hq0_diff_le : |(1 - askingQ0 M ρ e) - (1 - qRho M ρ)| ≤ e ∧ 1 - askingQ0 M ρ e ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, ⟨by linarith only [hq0_lt_qr, qRho_le_half M hρa hρ1.le], by linarith only [hq1_pos, hq1_lt_q0]⟩⟩
    have hsub : (1 - askingQ0 M ρ e) - (1 - qRho M ρ) = (e - y) / ((M.m : ℝ) - 1) := by
      unfold askingQ0; ring
    rw [hsub, abs_of_nonneg (div_nonneg (by linarith only [hye]) hm1.le), div_le_iff₀ hm1]
    have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
    have hy0 : 0 < y := lt_trans (div_pos he.1 hm) hys.1.1
    nlinarith only [hm2, hy0, hye, he.1]
  have hFriv_diff_le : ∀ u ∈ Icc v₁ v₂,
      |askingFriv M ρ e u - (1 - qRho M ρ)| ≤ e ∧ askingFriv M ρ e u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have hu_mem : u ∈ Icc M.a 1 := ⟨le_trans hρa (le_trans hρv1.le hu.1), le_trans hu.2 hv21.le⟩
    have hv1_mem : v₁ ∈ Icc M.a 1 := ⟨le_trans hρa hρv1.le, le_trans hv1v2.le hv21.le⟩
    have hv2_mem : v₂ ∈ Icc M.a 1 := ⟨le_trans hρa hρv2.le, hv21.le⟩
    have hF1 := M.F_strictMonoOn.monotoneOn hv1_mem hu_mem hu.1
    have hF2 := M.F_strictMonoOn.monotoneOn hu_mem hv2_mem hu.2
    have hlo : 1 - askingQ0 M ρ e ≤ askingFriv M ρ e u := by
      rw [← hFriv1]; unfold askingFriv
      have := div_le_div_of_nonneg_right (by linarith only [hF1] : M.F v₂ - M.F u ≤ M.F v₂ - M.F v₁) hm1.le
      linarith only [this]
    have hhi : askingFriv M ρ e u ≤ 1 - askingQ1 M ρ e := by
      unfold askingFriv
      have hsub : 0 ≤ (M.F (askingV2 M ρ e) - M.F u) / ((M.m : ℝ) - 1) :=
        div_nonneg (sub_nonneg.mpr hF2) hm1.le
      linarith only [hsub]
    have hsub_hi : (1 - askingQ1 M ρ e) - (1 - qRho M ρ) = y := by unfold askingQ1; ring
    refine ⟨?_, ⟨by linarith only [hlo, hq0_diff_le.2.1], by linarith only [hhi, hq1_pos]⟩⟩
    rw [abs_of_nonneg (by linarith only [hlo, hq0_lt_qr])]
    linarith only [hhi, hsub_hi, hye]
  have hgA_le : (∀ u ∈ Icc ρ v₁, |(1 - askingQ0 M ρ e) - M.A u| ≤ e) ∧
      (∀ u ∈ Icc v₁ v₂, |askingFriv M ρ e u - M.A u| ≤ e) := by
    constructor
    · intro u hu
      have h1 := (hA_diff_le u ⟨hu.1, le_trans hu.2 hv1v2.le⟩).1
      have hA_ge : 1 - qRho M ρ ≤ M.A u := by
        rw [hAρ_eq]; unfold Market.A
        have hF := M.F_strictMonoOn.monotoneOn ⟨hρa, hρ1.le⟩ ⟨le_trans hρa hu.1, le_trans hu.2 (le_trans hv1v2.le hv21.le)⟩ hu.1
        have := div_le_div_of_nonneg_right (by linarith only [hF] : 1 - M.F u ≤ 1 - M.F ρ) hm.le
        linarith only [this]
      rw [abs_le]; constructor <;> linarith only [abs_le.mp h1, abs_le.mp hq0_diff_le.1, hA_ge, hq0_lt_qr]
    · intro u hu
      have h1 := (hA_diff_le u ⟨le_trans hρv1.le hu.1, hu.2⟩).1
      have h2 := (hFriv_diff_le u hu).1
      have hA_ge : 1 - qRho M ρ ≤ M.A u := by
        rw [hAρ_eq]; unfold Market.A
        have hF := M.F_strictMonoOn.monotoneOn ⟨hρa, hρ1.le⟩ ⟨le_trans hρa (le_trans hρv1.le hu.1), le_trans hu.2 hv21.le⟩ (le_trans hρv1.le hu.1)
        have := div_le_div_of_nonneg_right (by linarith only [hF] : 1 - M.F u ≤ 1 - M.F ρ) hm.le
        linarith only [this]
      have hF_ge : 1 - qRho M ρ ≤ askingFriv M ρ e u := by
        have hlo : 1 - askingQ0 M ρ e ≤ askingFriv M ρ e u := by
          rw [← hFriv1]; unfold askingFriv
          have hF1 := M.F_strictMonoOn.monotoneOn ⟨le_trans hρa hρv1.le, le_trans hv1v2.le hv21.le⟩
            ⟨le_trans hρa (le_trans hρv1.le hu.1), le_trans hu.2 hv21.le⟩ hu.1
          have := div_le_div_of_nonneg_right (by linarith only [hF1] : M.F v₂ - M.F u ≤ M.F v₂ - M.F v₁) hm1.le
          linarith only [this]
        linarith only [hlo, hq0_lt_qr]
      rw [abs_le]; constructor <;> linarith only [abs_le.mp h1, abs_le.mp h2, hA_ge, hF_ge]
  set A₀ := 1 - qRho M ρ
  set I_du := (∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u)) +
      (∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u))
  have hcast_n1 : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
  have hsub_n2 : M.n - 1 - 1 = M.n - 2 := by omega
  have hE1 : |(surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v₂ -
        surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v₂) - cpow * I_du| ≤
      ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * ((M.m : ℝ) / fmin) * e ^ 3 := by
    have hcont1_a : ContinuousOn (fun u => (1 - askingQ0 M ρ e) ^ (M.n - 1) - M.A u ^ (M.n - 1)) (Icc ρ v₁) :=
      continuousOn_const.sub (hA_cont.mono (Icc_subset_Icc le_rfl hv1v2.le))
    have hcont1_b : ContinuousOn (fun u => cpow * ((1 - askingQ0 M ρ e) - M.A u)) (Icc ρ v₁) :=
      continuousOn_const.mul (continuousOn_const.sub (M.A_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))))
    have hcont2_a : ContinuousOn (fun u => askingFriv M ρ e u ^ (M.n - 1) - M.A u ^ (M.n - 1)) (Icc v₁ v₂) :=
      hFriv_cont.sub (hA_cont.mono (Icc_subset_Icc hρv1.le le_rfl))
    have hcont2_b : ContinuousOn (fun u => cpow * (askingFriv M ρ e u - M.A u)) (Icc v₁ v₂) := by
      have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      have hA := M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      unfold askingFriv; fun_prop
    have hrew : (surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v₂ -
        surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v₂) - cpow * I_du =
      (∫ u in ρ..v₁, (((1 - askingQ0 M ρ e) ^ (M.n - 1) - M.A u ^ (M.n - 1)) - cpow * ((1 - askingQ0 M ρ e) - M.A u))) +
      (∫ u in v₁..v₂, ((askingFriv M ρ e u ^ (M.n - 1) - M.A u ^ (M.n - 1)) - cpow * (askingFriv M ρ e u - M.A u))) := by
      rw [hs_diff, intervalIntegral.integral_sub
          ((hcont1_a.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable)
          ((hcont1_b.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable),
        intervalIntegral.integral_sub
          ((hcont2_a.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable)
          ((hcont2_b.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      dsimp [I_du]; ring
    rw [hrew]
    have hn2 : 0 ≤ (M.n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast M.hn)
    have hnn12 : 0 ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) := mul_nonneg hn1.le hn2
    have hb1 : |∫ u in ρ..v₁, (((1 - askingQ0 M ρ e) ^ (M.n - 1) - M.A u ^ (M.n - 1)) -
          cpow * ((1 - askingQ0 M ρ e) - M.A u))| ≤
        ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 * (v₁ - ρ) := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ) (b := v₁)
        (C := ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2) (fun u hu => by
          rw [uIoc_of_le hρv1.le] at hu
          have hu' : u ∈ Icc ρ v₁ := Ioc_subset_Icc_self hu
          rw [Real.norm_eq_abs]
          have hp := pow_diff_linear_bound (M.n - 1) (by have := M.hn; omega) hAρ_mem
            hq0_diff_le.2 (hA_diff_le u ⟨hu'.1, le_trans hu'.2 hv1v2.le⟩).2
          rw [hcast_n1, hsub_n2] at hp
          have hmax : max |(1 - askingQ0 M ρ e) - A₀| |M.A u - A₀| ≤ e :=
            max_le hq0_diff_le.1 (hA_diff_le u ⟨hu'.1, le_trans hu'.2 hv1v2.le⟩).1
          have hdiff : |(1 - askingQ0 M ρ e) - M.A u| ≤ e := hgA_le.1 u hu'
          calc _ ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 1 - 1) * |(1 - askingQ0 M ρ e) - M.A u| *
                max |(1 - askingQ0 M ρ e) - A₀| |M.A u - A₀| := hp
            _ = (((M.n : ℝ) - 1) * ((M.n : ℝ) - 2)) *
                (|(1 - askingQ0 M ρ e) - M.A u| * max |(1 - askingQ0 M ρ e) - A₀| |M.A u - A₀|) := by ring
            _ ≤ (((M.n : ℝ) - 1) * ((M.n : ℝ) - 2)) * (e * e) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hdiff hmax (le_max_of_le_left (abs_nonneg _)) he.1.le) hnn12
            _ = ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 := by ring)
      rwa [abs_of_nonneg (sub_nonneg.mpr hρv1.le)] at h
    have hb2 : |∫ u in v₁..v₂, ((askingFriv M ρ e u ^ (M.n - 1) - M.A u ^ (M.n - 1)) -
          cpow * (askingFriv M ρ e u - M.A u))| ≤
        ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 * (v₂ - v₁) := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := v₁) (b := v₂)
        (C := ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2) (fun u hu => by
          rw [uIoc_of_le hv1v2.le] at hu
          have hu' : u ∈ Icc v₁ v₂ := Ioc_subset_Icc_self hu
          rw [Real.norm_eq_abs]
          have hp := pow_diff_linear_bound (M.n - 1) (by have := M.hn; omega) hAρ_mem
            (hFriv_diff_le u hu').2 (hA_diff_le u ⟨le_trans hρv1.le hu'.1, hu'.2⟩).2
          rw [hcast_n1, hsub_n2] at hp
          have hmax : max |askingFriv M ρ e u - A₀| |M.A u - A₀| ≤ e :=
            max_le (hFriv_diff_le u hu').1 (hA_diff_le u ⟨le_trans hρv1.le hu'.1, hu'.2⟩).1
          have hdiff : |askingFriv M ρ e u - M.A u| ≤ e := hgA_le.2 u hu'
          calc _ ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 1 - 1) * |askingFriv M ρ e u - M.A u| *
                max |askingFriv M ρ e u - A₀| |M.A u - A₀| := hp
            _ = (((M.n : ℝ) - 1) * ((M.n : ℝ) - 2)) *
                (|askingFriv M ρ e u - M.A u| * max |askingFriv M ρ e u - A₀| |M.A u - A₀|) := by ring
            _ ≤ (((M.n : ℝ) - 1) * ((M.n : ℝ) - 2)) * (e * e) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hdiff hmax (le_max_of_le_left (abs_nonneg _)) he.1.le) hnn12
            _ = ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 := by ring)
      rwa [abs_of_nonneg (sub_nonneg.mpr hv1v2.le)] at h
    have hnn_e2 : 0 ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 := by positivity
    calc _ ≤ _ + _ := abs_add_le _ _
      _ ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 * (v₁ - ρ) +
          ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 * (v₂ - v₁) := add_le_add hb1 hb2
      _ = ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 * (v₂ - ρ) := by ring
      _ ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * e ^ 2 * ((M.m : ℝ) * e / fmin) :=
          mul_le_mul_of_nonneg_left hv2_sub_ρ hnn_e2
      _ = ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * ((M.m : ℝ) / fmin) * e ^ 3 := by ring
  have hE2 : |cpow * I_du - (cpow / M.f ρ) * I_f| ≤ cpow * η_f * ((M.m : ℝ) / fmin) * e ^ 2 := by
    have hrew : cpow * I_du - (cpow / M.f ρ) * I_f =
        cpow * ((∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u) * (1 - M.f u / M.f ρ)) +
          (∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u) * (1 - M.f u / M.f ρ))) := by
      have hA1 := M.A_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))
      have hf1 := M.hf_cont.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))
      have hF2 := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      have hA2 := M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      have hf2 := M.hf_cont.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      have hi1a : IntervalIntegrable (fun u => (1 - askingQ0 M ρ e) - M.A u) volume ρ v₁ :=
        ((continuousOn_const.sub hA1).mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable
      have hi1b : IntervalIntegrable (fun u => ((1 - askingQ0 M ρ e) - M.A u) * M.f u) volume ρ v₁ :=
        (((continuousOn_const.sub hA1).mul hf1).mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable
      have hi2a : IntervalIntegrable (fun u => askingFriv M ρ e u - M.A u) volume v₁ v₂ := by
        have hc' : ContinuousOn (fun u => askingFriv M ρ e u - M.A u) (Icc v₁ v₂) := by
          unfold askingFriv; fun_prop
        exact (hc'.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable
      have hi2b : IntervalIntegrable (fun u => (askingFriv M ρ e u - M.A u) * M.f u) volume v₁ v₂ := by
        have hc' : ContinuousOn (fun u => (askingFriv M ρ e u - M.A u) * M.f u) (Icc v₁ v₂) := by
          unfold askingFriv; fun_prop
        exact (hc'.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable
      have h1 : (∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u) * (1 - M.f u / M.f ρ)) =
          (∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u)) -
            (∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u) * M.f u) / M.f ρ := by
        rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hi1a (hi1b.div_const _)]
        congr 1; ext u; ring
      have h2 : (∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u) * (1 - M.f u / M.f ρ)) =
          (∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u)) -
            (∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u) * M.f u) / M.f ρ := by
        rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hi2a (hi2b.div_const _)]
        congr 1; ext u; ring
      rw [h1, h2]; dsimp [I_du, I_f]; ring
    rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg hn1.le (pow_nonneg hAρ_mem.1 _))]
    have hb1 : |∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u) * (1 - M.f u / M.f ρ)| ≤
        e * η_f * (v₁ - ρ) := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ) (b := v₁)
        (C := e * η_f) (fun u hu => by
          rw [uIoc_of_le hρv1.le] at hu
          have hu' : u ∈ Icc ρ v₁ := Ioc_subset_Icc_self hu
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hgA_le.1 u hu') (hf_ratio u ⟨hu'.1, le_trans hu'.2 hv1v2.le⟩) (abs_nonneg _) he.1.le)
      rwa [abs_of_nonneg (sub_nonneg.mpr hρv1.le)] at h
    have hb2 : |∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u) * (1 - M.f u / M.f ρ)| ≤
        e * η_f * (v₂ - v₁) := by
      rw [← Real.norm_eq_abs]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := v₁) (b := v₂)
        (C := e * η_f) (fun u hu => by
          rw [uIoc_of_le hv1v2.le] at hu
          have hu' : u ∈ Icc v₁ v₂ := Ioc_subset_Icc_self hu
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hgA_le.2 u hu') (hf_ratio u ⟨le_trans hρv1.le hu'.1, hu'.2⟩) (abs_nonneg _) he.1.le)
      rwa [abs_of_nonneg (sub_nonneg.mpr hv1v2.le)] at h
    have hcpow_nn : 0 ≤ cpow := mul_nonneg hn1.le (pow_nonneg hAρ_mem.1 _)
    have hsum : |(∫ u in ρ..v₁, ((1 - askingQ0 M ρ e) - M.A u) * (1 - M.f u / M.f ρ)) +
        (∫ u in v₁..v₂, (askingFriv M ρ e u - M.A u) * (1 - M.f u / M.f ρ))| ≤
        η_f * ((M.m : ℝ) / fmin) * e ^ 2 := by
      calc _ ≤ _ + _ := abs_add_le _ _
        _ ≤ e * η_f * (v₁ - ρ) + e * η_f * (v₂ - v₁) := add_le_add hb1 hb2
        _ = e * η_f * (v₂ - ρ) := by ring
        _ ≤ e * η_f * ((M.m : ℝ) * e / fmin) := mul_le_mul_of_nonneg_left hv2_sub_ρ (mul_nonneg he.1.le hη_f_pos.le)
        _ = η_f * ((M.m : ℝ) / fmin) * e ^ 2 := by ring
    calc cpow * _ ≤ cpow * (η_f * ((M.m : ℝ) / fmin) * e ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hcpow_nn
      _ = cpow * η_f * ((M.m : ℝ) / fmin) * e ^ 2 := by ring
  have hsplit : (surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v₂ -
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v₂) - (cpow / M.f ρ) * I_f =
      ((surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v₂ -
        surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v₂) - cpow * I_du) +
      (cpow * I_du - (cpow / M.f ρ) * I_f) := by ring
  rw [hsplit]
  exact le_trans (abs_add_le _ _) (add_le_add hE1 hE2)

/-- Exact rival-surplus drop `s_eq(v₂) - s_dev(v₂)` has quadratic limit
`(n - 1) * (1 - q_ρ)^(n - 2) * ((m - 1) / (8 m f(ρ))) * e² + o(e²)`. -/
private lemma asking_high_surplus_drop_tendsto (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) :
    Tendsto (fun e =>
      (surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) (askingV2 M ρ e) -
       surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) (askingV2 M ρ e)) /
      e ^ 2)
      (𝓝[>] 0)
      (nhds (((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
        (((M.m : ℝ) - 1) / (8 * (M.m : ℝ) * M.f ρ)))) := by
  have hqpos := qRho_pos M hρa hρ1
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hfρ : 0 < M.f ρ := M.hf_pos ρ ⟨hρa, hρ1.le⟩
  obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
  obtain ⟨fmax, _, hf_hi⟩ := M.exists_f_max
  obtain ⟨Cy, hCy, hy_asym⟩ := askingY_asymptotic M hρa hρ1
  have hAρ_eq : 1 - qRho M ρ = M.A ρ := by unfold Market.A qRho; ring
  have hAρ_mem : 1 - qRho M ρ ∈ Icc (0 : ℝ) 1 := by
    rw [hAρ_eq]; have h := M.br_A_mem_Icc ⟨hρa, hρ1.le⟩
    exact ⟨(M.br_A_pos ⟨hρa, hρ1.le⟩).le, h.2⟩
  set A₀ : ℝ := 1 - qRho M ρ
  set cpow : ℝ := ((M.n : ℝ) - 1) * A₀ ^ (M.n - 2)
  set L0 : ℝ := cpow * (((M.m : ℝ) - 1) / (8 * (M.m : ℝ) * M.f ρ))
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K_lin : ℝ := cpow * ((M.m : ℝ) / fmin)
  have hK_lin_pos : 0 < K_lin := by
    have hApos : 0 < A₀ := by rw [hAρ_eq]; exact M.br_A_pos ⟨hρa, hρ1.le⟩
    positivity
  set η_f : ℝ := ε / (3 * K_lin)
  have hη_f_pos : 0 < η_f := by positivity
  obtain ⟨δ_f, hδ_f_pos, hδ_f⟩ := Metric.continuousWithinAt_iff.mp (M.hf_cont ρ ⟨hρa, hρ1.le⟩)
    (η_f * M.f ρ) (mul_pos hη_f_pos hfρ)
  have hv2_close : ∀ᶠ e in 𝓝[>] 0, askingV2 M ρ e - ρ < δ_f := by
    have h0 : Tendsto (fun e => askingV2 M ρ e - ρ) (𝓝[>] 0) (nhds 0) := by
      simpa [sub_self] using (askingV2_tendsto M hρa hρ1).sub (tendsto_const_nhds (x := ρ))
    exact h0.eventually (Iio_mem_nhds hδ_f_pos)
  set C_err : ℝ :=
    (((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * ((M.m : ℝ) / fmin)) +
    (cpow / M.f ρ) * (Cy / ((M.m : ℝ) - 1) + (M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1)) + Cy / 2) + 1
  have hC_err_pos : 0 < C_err := by
    have hn2 : 0 ≤ (M.n : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast M.hn)
    have hcpow_nn : 0 ≤ cpow := mul_nonneg hn1.le (pow_nonneg hAρ_mem.1 _)
    have h1 : 0 ≤ ((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * ((M.m : ℝ) / fmin) := by positivity
    have h2 : 0 ≤ (cpow / M.f ρ) *
        (Cy / ((M.m : ℝ) - 1) + (M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1)) + Cy / 2) := by positivity
    dsimp [C_err]; linarith only [h1, h2]
  have he_small : ∀ᶠ e in 𝓝[>] 0, e < min 1 (ε / (3 * C_err)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one (div_pos hε (by positivity : (0 : ℝ) < 3 * C_err)))]
      with e he using he.2
  filter_upwards [Ioo_mem_nhdsGT hqpos, hv2_close, he_small] with e he hv2_δ he_sm
  have hc := asking_coords M hρa hρ1 he.1 he.2
  have hv21 : askingV2 M ρ e < 1 := hc.2.2.2.2.2.2.2.1
  have hf_ratio : ∀ u ∈ Icc ρ (askingV2 M ρ e), |1 - M.f u / M.f ρ| ≤ η_f := by
    intro u hu
    have hdist : dist u ρ < δ_f := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]; linarith only [hu.2, hv2_δ]
    have hfd := hδ_f ⟨le_trans hρa hu.1, le_trans hu.2 hv21.le⟩ hdist
    rw [Real.dist_eq] at hfd
    have hid : 1 - M.f u / M.f ρ = -(M.f u - M.f ρ) / M.f ρ := by field_simp [hfρ.ne']; ring
    rw [hid, abs_div, abs_neg, abs_of_pos hfρ, div_le_iff₀ hfρ]
    exact hfd.le
  set I_f := (∫ u in ρ..askingV1 M ρ e, ((1 - askingQ0 M ρ e) - M.A u) * M.f u) +
      (∫ u in askingV1 M ρ e..askingV2 M ρ e, (askingFriv M ρ e u - M.A u) * M.f u)
  have hE12 := asking_high_surplus_drop_lin_bound M hρ0 hρ1 hρa hfmin hf_lo ⟨fmax, hf_hi⟩ hη_f_pos he hf_ratio
  have hK_eq : cpow * η_f * ((M.m : ℝ) / fmin) * e ^ 2 = (ε / 3) * e ^ 2 := by
    have h1 : cpow * η_f * ((M.m : ℝ) / fmin) = K_lin * η_f := by dsimp [K_lin]; ring
    have h2 : K_lin * η_f = ε / 3 := by dsimp [η_f]; field_simp [hK_lin_pos.ne']
    rw [h1, h2]
  have hE3 : |(cpow / M.f ρ) * I_f + L0 * e ^ 2| ≤
      (cpow / M.f ρ) * (Cy / ((M.m : ℝ) - 1) + (M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1)) + Cy / 2) * e ^ 3 := by
    have hfe := asking_weighted_f_integral M hρa hρ1 he
    set dy := askingY M ρ e - (((M.m : ℝ) + 1) / (2 * (M.m : ℝ))) * e
    have hdy : |dy| ≤ Cy * e ^ 2 := hy_asym e he
    have he1 : e ≤ 1 := (lt_of_lt_of_le he_sm (min_le_left _ _)).le
    have hrew : (cpow / M.f ρ) * I_f + L0 * e ^ 2 =
        -(cpow / M.f ρ) * ((e / ((M.m : ℝ) - 1)) * dy +
          ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * dy ^ 2 + (e / 2) * dy) := by
      have hIf_eq : I_f = -((M.m : ℝ) - 1) / (8 * (M.m : ℝ)) * e ^ 2 -
          (e / ((M.m : ℝ) - 1)) * dy - ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * dy ^ 2 - (e / 2) * dy := hfe
      rw [hIf_eq]; dsimp only [L0]; ring
    rw [hrew, abs_mul, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hn1.le (pow_nonneg hAρ_mem.1 _)) hfρ.le)]
    have hdy_sq : |dy ^ 2| ≤ Cy ^ 2 * e ^ 3 := by
      rw [abs_pow]
      have h1 : |dy| ^ 2 ≤ (Cy * e ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdy 2
      have h2 : e ^ 4 ≤ e ^ 3 := by
        calc e ^ 4 = e ^ 3 * e := by ring
          _ ≤ e ^ 3 * 1 := mul_le_mul_of_nonneg_left he1 (pow_nonneg he.1.le 3)
          _ = e ^ 3 := mul_one _
      calc |dy| ^ 2 ≤ Cy ^ 2 * e ^ 4 := by linarith only [h1]
        _ ≤ Cy ^ 2 * e ^ 3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg Cy)
    have ha1 : |(e / ((M.m : ℝ) - 1)) * dy| ≤ (Cy / ((M.m : ℝ) - 1)) * e ^ 3 := by
      rw [abs_mul, abs_of_pos (div_pos he.1 hm1)]
      calc (e / ((M.m : ℝ) - 1)) * |dy| ≤ (e / ((M.m : ℝ) - 1)) * (Cy * e ^ 2) :=
            mul_le_mul_of_nonneg_left hdy (div_pos he.1 hm1).le
        _ = (Cy / ((M.m : ℝ) - 1)) * e ^ 3 := by ring
    have ha2 : |((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * dy ^ 2| ≤
        ((M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1))) * e ^ 3 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      calc ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * |dy ^ 2|
          ≤ ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * (Cy ^ 2 * e ^ 3) :=
            mul_le_mul_of_nonneg_left hdy_sq (by positivity)
        _ = ((M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1))) * e ^ 3 := by ring
    have ha3 : |(e / 2) * dy| ≤ (Cy / 2) * e ^ 3 := by
      rw [abs_mul, abs_of_pos (by linarith only [he.1])]
      calc (e / 2) * |dy| ≤ (e / 2) * (Cy * e ^ 2) := mul_le_mul_of_nonneg_left hdy (by linarith only [he.1])
        _ = (Cy / 2) * e ^ 3 := by ring
    have htri : |(e / ((M.m : ℝ) - 1)) * dy + ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * dy ^ 2 + (e / 2) * dy| ≤
        (Cy / ((M.m : ℝ) - 1) + (M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1)) + Cy / 2) * e ^ 3 := by
      have t1 := abs_add_le ((e / ((M.m : ℝ) - 1)) * dy + ((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * dy ^ 2) ((e / 2) * dy)
      have t2 := abs_add_le ((e / ((M.m : ℝ) - 1)) * dy) (((M.m : ℝ) / (2 * ((M.m : ℝ) - 1))) * dy ^ 2)
      linarith only [t1, t2, ha1, ha2, ha3]
    calc (cpow / M.f ρ) * _ ≤ (cpow / M.f ρ) * ((Cy / ((M.m : ℝ) - 1) +
            (M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1)) + Cy / 2) * e ^ 3) :=
          mul_le_mul_of_nonneg_left htri (div_nonneg (mul_nonneg hn1.le (pow_nonneg hAρ_mem.1 _)) hfρ.le)
      _ = _ := by ring
  set Sdrop := surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) (askingV2 M ρ e) -
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) (askingV2 M ρ e)
  have htot : |Sdrop - L0 * e ^ 2| ≤ (ε / 3) * e ^ 2 + C_err * e ^ 3 := by
    have hsplit : Sdrop - L0 * e ^ 2 =
        -(((-Sdrop) - (cpow / M.f ρ) * I_f) + ((cpow / M.f ρ) * I_f + L0 * e ^ 2)) := by ring
    rw [hsplit, abs_neg]
    have h1 := abs_add_le ((-Sdrop) - (cpow / M.f ρ) * I_f) ((cpow / M.f ρ) * I_f + L0 * e ^ 2)
    have hnegS : -Sdrop =
        surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) (askingV2 M ρ e) -
        surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) (askingV2 M ρ e) := by
      dsimp only [Sdrop]; ring
    rw [hnegS] at h1 ⊢
    dsimp only at hE12
    have hC_ge := mul_le_mul_of_nonneg_right (show (((M.n : ℝ) - 1) * ((M.n : ℝ) - 2) * ((M.m : ℝ) / fmin)) +
        (cpow / M.f ρ) * (Cy / ((M.m : ℝ) - 1) + (M.m : ℝ) * Cy ^ 2 / (2 * ((M.m : ℝ) - 1)) + Cy / 2) ≤ C_err by
      dsimp only [C_err]; linarith only []) (pow_nonneg he.1.le 3)
    rw [add_mul] at hC_ge
    linarith only [h1, hE12, hK_eq, hE3, hC_ge]
  rw [Real.dist_eq]
  have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he.1
  have hid : Sdrop / e ^ 2 - L0 = (Sdrop - L0 * e ^ 2) / e ^ 2 := by
    rw [sub_div (a := Sdrop), mul_div_cancel_right₀ _ he2_pos.ne']
  rw [hid, abs_div, abs_of_pos he2_pos]
  have hlt : C_err * e < ε / 3 := by
    have h1 : e < ε / (3 * C_err) := lt_of_lt_of_le he_sm (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * C_err)).mp h1
    linarith only [h2]
  have hdiv_eq : ((ε / 3) * e ^ 2 + C_err * e ^ 3) / e ^ 2 = ε / 3 + C_err * e := by
    rw [add_div, mul_div_cancel_right₀ _ he2_pos.ne',
      show C_err * e ^ 3 = (C_err * e) * e ^ 2 by ring, mul_div_cancel_right₀ _ he2_pos.ne']
  calc |Sdrop - L0 * e ^ 2| / e ^ 2
      ≤ ((ε / 3) * e ^ 2 + C_err * e ^ 3) / e ^ 2 := div_le_div_of_nonneg_right htot he2_pos.le
    _ = ε / 3 + C_err * e := hdiv_eq
    _ < ε := by linarith only [hlt, hε]

/-- Exact SPA welfare formula on `[ρ, 1]` for any piecewise-constant-`θ_j` visit strategy:
`n * ∫_a^1 v * x_j(v) * θ_j(v) * f(v) dv = ρ * (1 - F_j(ρ)^n) + ∫_ρ^1 (1 - F_j(v)^n) dv`. -/
private lemma welfare_SPA_piece_ibp (M : Market) {b0 b1 : ℝ} (hb0a : M.a ≤ b0) (hb : b0 ≤ b1)
    (hb11 : b1 ≤ 1) {Fj : ℝ → ℝ} {c : ℝ}
    (hFj_cont : ContinuousOn Fj (Icc b0 b1))
    (hFj_deriv : ∀ v ∈ Ioo b0 b1, HasDerivAt Fj (c * M.f v) v) :
    (M.n : ℝ) * ∫ v in b0..b1, v * Fj v ^ (M.n - 1) * c * M.f v =
      b1 * Fj b1 ^ M.n - b0 * Fj b0 ^ M.n - ∫ v in b0..b1, Fj v ^ M.n := by
  have hFc : ContinuousOn M.f (Icc b0 b1) := M.hf_cont.mono (Icc_subset_Icc hb0a hb11)
  have hderiv : ∀ v ∈ Ioo b0 b1,
      HasDerivAt (fun x => Fj x ^ M.n) ((M.n : ℝ) * Fj v ^ (M.n - 1) * (c * M.f v)) v :=
    fun v hv => (hFj_deriv v hv).pow M.n
  have hibp := ibp_of_hasDerivAt_of_le hb continuousOn_id (hFj_cont.pow M.n)
    (fun v _ => hasDerivAt_id v) hderiv
    (((continuousOn_const.mul (hFj_cont.pow M.n)).mono (by rw [uIcc_of_le hb])).intervalIntegrable)
    (((continuousOn_id.mul ((continuousOn_const.mul (hFj_cont.pow (M.n - 1))).mul
      (continuousOn_const.mul hFc))).mono (by rw [uIcc_of_le hb])).intervalIntegrable)
  simp only [id_eq, one_mul, Pi.pow_apply] at hibp
  rw [← intervalIntegral.integral_const_mul]
  have hcongr : (∫ v in b0..b1, (M.n : ℝ) * (v * Fj v ^ (M.n - 1) * c * M.f v)) =
      ∫ v in b0..b1, v * ((M.n : ℝ) * Fj v ^ (M.n - 1) * (c * M.f v)) := by
    congr 1; ext v; ring
  rw [hcongr]
  linarith

/-- Strict Chebyshev integral inequality on `[ρ, v₁]`: pooling at constant `barx = poolAvg n (1 - t₀) (1 - q₁)`
strictly lowers seller 0's welfare on `[ρ, v₁]` relative to efficient allocation `F₀(v)^(n-1)`. -/
private lemma asking_chebyshev_strict (M : Market) {ρ : ℝ} (hρa : M.a ≤ ρ) (hρ1 : ρ < 1)
    {e : ℝ} (he0 : 0 < e) (heq : e < qRho M ρ) :
    let v₁ := askingV1 M ρ e
    let q₁ := askingQ1 M ρ e
    let barx := askingBarX M ρ e
    let F₀ : ℝ → ℝ := fun v => 1 - q₁ - (M.F v₁ - M.F v)
    ∫ v in ρ..v₁, v * barx * M.f v < ∫ v in ρ..v₁, v * F₀ v ^ (M.n - 1) * M.f v := by
  intro v₁ q₁ barx F₀
  set t₀ := askingT0 M ρ e
  have hc := asking_coords M hρa hρ1 he0 heq
  rcases hc with ⟨hq1_pos, _, _, _, ht0_lt1, hρv1, hv1v2, hv21, hFv1, _, _, _, _, hbarx, _, _⟩
  have hF0_ρ : F₀ ρ = 1 - t₀ := by dsimp [F₀, t₀]; rw [hFv1]; unfold askingT0; ring
  have hF0_v1 : F₀ v₁ = 1 - q₁ := by dsimp [F₀]; ring
  have ht0_gt_q1 : q₁ < t₀ := by dsimp [t₀]; unfold askingT0; linarith
  have hF0_lt : F₀ ρ < F₀ v₁ := by rw [hF0_ρ, hF0_v1]; linarith
  have hF0_nn : 0 ≤ F₀ ρ := by rw [hF0_ρ]; linarith
  have hF0_cont : ContinuousOn F₀ (Icc ρ v₁) :=
    continuousOn_const.sub (continuousOn_const.sub (M.F_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))))
  have hF0_mono : StrictMonoOn F₀ (Icc ρ v₁) := by
    intro x hx y hy hxy
    have hFlt := M.F_strictMonoOn ⟨le_trans hρa hx.1, le_trans hx.2 (le_trans hv1v2.le hv21.le)⟩
      ⟨le_trans hρa hy.1, le_trans hy.2 (le_trans hv1v2.le hv21.le)⟩ hxy
    dsimp [F₀]; linarith
  -- Mean-zero identity: `∫_ρ^{v₁} (F₀(v)^(n-1) - barx) * f(v) dv = 0`
  have hzero : ∫ v in ρ..v₁, (F₀ v ^ (M.n - 1) - barx) * M.f v = 0 := by
    have hderiv : ∀ v ∈ Ioo ρ v₁,
        HasDerivAt (fun x => F₀ x ^ M.n / (M.n : ℝ) - barx * M.F x)
          ((F₀ v ^ (M.n - 1) - barx) * M.f v) v := by
      intro v hv
      have hv_open : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt hρa hv.1, lt_trans hv.2 (lt_trans hv1v2 hv21)⟩
      have hF0d : HasDerivAt F₀ (M.f v) v := by
        have h := ((M.hF_deriv_open v hv_open).const_sub (M.F v₁)).const_sub (1 - q₁)
        simpa [F₀] using h
      have h1 := (hF0d.pow M.n).div_const (M.n : ℝ)
      have h2 := (M.hF_deriv_open v hv_open).const_mul barx
      convert h1.sub h2 using 1
      field_simp [M.n_pos_real.ne']
    have hcontP : ContinuousOn (fun x => F₀ x ^ M.n / (M.n : ℝ) - barx * M.F x) (Icc ρ v₁) :=
      ((hF0_cont.pow M.n).div_const _).sub (continuousOn_const.mul (M.F_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))))
    have hcontg : ContinuousOn (fun v => (F₀ v ^ (M.n - 1) - barx) * M.f v) (Icc ρ v₁) :=
      ((hF0_cont.pow _).sub continuousOn_const).mul (M.hf_cont.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρv1.le hcontP hderiv
      (hcontg.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable, hF0_ρ, hF0_v1, hFv1]
    have hpool := poolAvg_mul_sub (n := M.n) (by have := M.hn; omega) (1 - t₀) (1 - q₁)
    rw [← hbarx] at hpool
    have hsub : (1 - q₁) - (1 - t₀) = e := by dsimp [t₀]; unfold askingT0; ring
    rw [hsub] at hpool
    have hgoal : ((1 - q₁) ^ M.n / (M.n : ℝ) - barx * (M.F ρ + e)) -
        ((1 - t₀) ^ M.n / (M.n : ℝ) - barx * M.F ρ) =
        ((1 - q₁) ^ M.n - (1 - t₀) ^ M.n) / (M.n : ℝ) - barx * e := by ring
    rw [hgoal, hpool, sub_self]
  -- Unique crossing point `v_c ∈ (ρ, v₁)` where `F₀(v_c)^(n-1) = barx`
  have hbds := poolAvg_strict_bounds M.hn (by linarith : 0 ≤ 1 - t₀) (by linarith : 1 - t₀ < 1 - q₁)
  rw [← hbarx] at hbds
  have hcross_lo : F₀ ρ ^ (M.n - 1) < barx := by rw [hF0_ρ]; exact hbds.1
  have hcross_hi : barx < F₀ v₁ ^ (M.n - 1) := by rw [hF0_v1]; exact hbds.2
  obtain ⟨vc, hvc_cc, hvc_eq⟩ := intermediate_value_Icc hρv1.le (hF0_cont.pow (M.n - 1)) ⟨hcross_lo.le, hcross_hi.le⟩
  change F₀ vc ^ (M.n - 1) = barx at hvc_eq
  have hvc_oo : vc ∈ Ioo ρ v₁ := by
    refine ⟨lt_of_le_of_ne hvc_cc.1 ?_, lt_of_le_of_ne hvc_cc.2 ?_⟩
    · intro h; rw [← h] at hvc_eq; linarith
    · intro h; rw [h] at hvc_eq; linarith
  -- Rewrite difference as `∫_ρ^{v₁} (v - vc) * (F₀(v)^(n-1) - barx) * f(v) dv > 0`
  have hfc : ContinuousOn M.f (Icc ρ v₁) := M.hf_cont.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))
  have hcont_lhs : ContinuousOn (fun v => v * barx * M.f v) (Icc ρ v₁) :=
    (continuousOn_id.mul continuousOn_const).mul hfc
  have hcont_rhs : ContinuousOn (fun v => v * F₀ v ^ (M.n - 1) * M.f v) (Icc ρ v₁) :=
    (continuousOn_id.mul (hF0_cont.pow _)).mul hfc
  have hcont_shift : ContinuousOn (fun v => (v - vc) * (F₀ v ^ (M.n - 1) - barx) * M.f v) (Icc ρ v₁) :=
    ((continuousOn_id.sub continuousOn_const).mul ((hF0_cont.pow _).sub continuousOn_const)).mul hfc
  have hdiff_eq : (∫ v in ρ..v₁, v * F₀ v ^ (M.n - 1) * M.f v) - (∫ v in ρ..v₁, v * barx * M.f v) =
      ∫ v in ρ..v₁, (v - vc) * (F₀ v ^ (M.n - 1) - barx) * M.f v := by
    have hcont_vc : ContinuousOn (fun v => vc * (F₀ v ^ (M.n - 1) - barx) * M.f v) (Icc ρ v₁) :=
      ((continuousOn_const.mul ((hF0_cont.pow _).sub continuousOn_const)).mul hfc)
    have hsub := intervalIntegral.integral_sub (μ := volume)
      ((hcont_rhs.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable)
      ((hcont_lhs.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable)
    have hsub2 := intervalIntegral.integral_sub (μ := volume)
      (((hcont_rhs.sub hcont_lhs).mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable)
      ((hcont_vc.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable)
    have hvc_zero : ∫ v in ρ..v₁, vc * (F₀ v ^ (M.n - 1) - barx) * M.f v = 0 := by
      have heq : (fun v => vc * (F₀ v ^ (M.n - 1) - barx) * M.f v) =
          fun v => vc * ((F₀ v ^ (M.n - 1) - barx) * M.f v) := by ext v; ring
      rw [heq, intervalIntegral.integral_const_mul, hzero, mul_zero]
    rw [← hsub]
    calc (∫ v in ρ..v₁, (v * F₀ v ^ (M.n - 1) * M.f v - v * barx * M.f v))
        = (∫ v in ρ..v₁, (v * F₀ v ^ (M.n - 1) * M.f v - v * barx * M.f v)) - 0 := (sub_zero _).symm
      _ = (∫ v in ρ..v₁, (v * F₀ v ^ (M.n - 1) * M.f v - v * barx * M.f v)) -
            ∫ v in ρ..v₁, vc * (F₀ v ^ (M.n - 1) - barx) * M.f v := by rw [hvc_zero]
      _ = ∫ v in ρ..v₁, ((v * F₀ v ^ (M.n - 1) * M.f v - v * barx * M.f v) -
            vc * (F₀ v ^ (M.n - 1) - barx) * M.f v) := hsub2.symm
      _ = ∫ v in ρ..v₁, (v - vc) * (F₀ v ^ (M.n - 1) - barx) * M.f v := by congr 1; ext v; ring
  have hpos : 0 < ∫ v in ρ..v₁, (v - vc) * (F₀ v ^ (M.n - 1) - barx) * M.f v := by
    apply intervalIntegral.integral_pos hρv1 hcont_shift
    · intro v hv
      have hv_cc : v ∈ Icc ρ v₁ := Ioc_subset_Icc_self hv
      have hfv := (M.hf_pos v ⟨le_trans hρa hv_cc.1, le_trans hv_cc.2 (le_trans hv1v2.le hv21.le)⟩).le
      have hprod : 0 ≤ (v - vc) * (F₀ v ^ (M.n - 1) - barx) := by
        rcases le_or_gt v vc with hle | hgt
        · have hFle : F₀ v ^ (M.n - 1) ≤ barx := by
            rw [← hvc_eq]
            exact pow_le_pow_left₀ (le_trans hF0_nn (hF0_mono.monotoneOn (left_mem_Icc.mpr hρv1.le) hv_cc hv_cc.1))
              (hF0_mono.monotoneOn hv_cc hvc_cc hle) _
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hFle)
        · have hFge : barx ≤ F₀ v ^ (M.n - 1) := by
            rw [← hvc_eq]
            exact pow_le_pow_left₀ (le_trans hF0_nn (hF0_mono.monotoneOn (left_mem_Icc.mpr hρv1.le) hvc_cc hvc_cc.1))
              (hF0_mono.monotoneOn hvc_cc hv_cc hgt.le) _
          exact mul_nonneg (sub_nonneg.mpr hgt.le) (sub_nonneg.mpr hFge)
      exact mul_nonneg hprod hfv
    · let vm := (vc + v₁) / 2
      have hvm_gt : vc < vm := by dsimp [vm]; linarith [hvc_oo.2]
      have hvm_lt : vm < v₁ := by dsimp [vm]; linarith [hvc_oo.2]
      have hvm_cc : vm ∈ Icc ρ v₁ := ⟨le_trans hvc_cc.1 hvm_gt.le, hvm_lt.le⟩
      refine ⟨vm, hvm_cc, mul_pos (mul_pos (sub_pos.mpr hvm_gt) (sub_pos.mpr ?_))
        (M.hf_pos vm ⟨le_trans hρa hvm_cc.1, le_trans hvm_cc.2 (le_trans hv1v2.le hv21.le)⟩)⟩
      rw [← hvc_eq]
      exact pow_lt_pow_left₀ (hF0_mono hvc_cc hvm_cc hvm_gt)
        (le_trans hF0_nn (hF0_mono.monotoneOn (left_mem_Icc.mpr hρv1.le) hvc_cc hvc_cc.1)) M.n_sub_one_ne_zero
  linarith

/-- Exact decomposition of `BS_dev - BS_eq` at `[ρ, v₂]` and `[v₂, 1]`. -/
private lemma asking_BS_diff (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) {e : ℝ} (he0 : 0 < e) (heq : e < qRho M ρ)
    (hρβ : ρ < askingBeta M ρ e) (hβ1 : askingBeta M ρ e ≤ 1) :
    let profEq : Fin M.m → HierarchicalMech := fun _ => SPA ρ hρ0.le hρ1.le
    let s_eq : ℝ → ℝ := fun v =>
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v
    let s_dev : ℝ → ℝ := fun v =>
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v
    aggBuyerSurplus M (askingProfile M ρ (askingBeta M ρ e) hρ0.le hρβ hβ1) (askingVisit M ρ e) -
      aggBuyerSurplus M profEq (unifVisit M) =
      (M.n : ℝ) * ((∫ v in ρ..askingV2 M ρ e, (s_dev v - s_eq v) * M.f v) +
        (s_dev (askingV2 M ρ e) - s_eq (askingV2 M ρ e)) * (1 - M.F (askingV2 M ρ e))) := by
  intro profEq s_eq s_dev
  have hc := asking_coords M hρa hρ1 he0 heq
  rcases hc with ⟨_, _, _, _, _, hρv1, hv1v2, hv21, _, _, _, _, _, _, hv1β, hβv2⟩
  set β := askingBeta M ρ e
  set v₁ := askingV1 M ρ e
  set v₂ := askingV2 M ρ e
  set prof := askingProfile M ρ β hρ0.le hρβ hβ1
  set θ := askingVisit M ρ e
  have hρv2 : ρ < v₂ := lt_trans hρv1 hv1v2
  have hsum_dev : ∀ v ∈ Icc M.a 1,
      ∑ j : Fin M.m, θ.θ j v * surplus M (prof j) (effDist M θ j) v = s_dev v := by
    intro v hv
    have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
    have hterm : ∀ j : Fin M.m,
        θ.θ j v * surplus M (prof j) (effDist M θ j) v = θ.θ j v * s_dev v := by
      intro j
      by_cases hj0 : j = seller0 M
      · subst hj0
        by_cases hv_in : v ∈ Ioo v₁ v₂
        · have hθ0 : θ.θ (seller0 M) v = 0 := by
            dsimp [θ]; unfold askingVisit; dsimp
            have h1 : ¬(ρ ≤ v ∧ v ≤ askingV1 M ρ e) := fun h => by linarith [h.2, hv_in.1]
            have h2 : askingV1 M ρ e < v ∧ v < askingV2 M ρ e := hv_in
            simp [h1, h2]
          rw [hθ0, zero_mul, zero_mul]
        · congr 1
          have hp0 : prof (seller0 M) = askingMech ρ β hρ0.le hρβ hβ1 := by simp [prof, askingProfile]
          rw [hp0, surplus_askingVisit_seller0 M hρ0 hρ1 hρa he0 heq hv0 hv.2 hρβ hβ1]
          dsimp [s_dev]
          rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he0 heq (rivalIdx_ne_seller0 M) hv0 hv.2]
          have hbal := askingBeta_balance M hρa hρ1 he0 heq
          by_cases hvρ : v ≤ ρ
          · simp [hvρ]
          · by_cases hvv1 : v ≤ v₁
            · have hvβ : v ≤ askingBeta M ρ e := le_trans hvv1 hv1β.le
              have hv1' : v ≤ askingV1 M ρ e := hvv1
              simp [hvρ, hv1', hvβ]
            · push Not at hvv1
              have hvv2 : v₂ ≤ v := by
                by_contra hlt; push Not at hlt; exact hv_in ⟨hvv1, hlt⟩
              have hvβ' : ¬v ≤ askingBeta M ρ e := not_le.mpr (lt_of_lt_of_le hβv2 hvv2)
              have hv1' : ¬v ≤ askingV1 M ρ e := not_le.mpr hvv1
              by_cases hveq : v = v₂
              · subst hveq
                have hv2' : askingV2 M ρ e ≤ askingV2 M ρ e := le_rfl
                simp only [hvρ, hvβ', hv1', v₂, hv2', ↓reduceIte]
                exact hbal
              · have hgt : v₂ < v := lt_of_le_of_ne hvv2 (Ne.symm hveq)
                have hv2' : ¬v ≤ askingV2 M ρ e := not_le.mpr hgt
                simp only [hvρ, hvβ', hv1', hv2', ↓reduceIte]
                linarith [hbal]
      · congr 1
        have hpj : prof j = SPA ρ hρ0.le (le_trans hρβ.le hβ1) := by simp [prof, askingProfile, hj0]
        rw [hpj, surplus_askingVisit_rival M hρ0 hρ1 hρa he0 heq hj0 hv0 hv.2]
        dsimp [s_dev]
        rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he0 heq (rivalIdx_ne_seller0 M) hv0 hv.2]
    simp_rw [hterm, ← Finset.sum_mul, θ.hsum v hv, one_mul]
  have hsum_eq : ∀ v ∈ Icc M.a 1,
      ∑ j : Fin M.m, (unifVisit M).θ j v * surplus M (profEq j) (effDist M (unifVisit M) j) v = s_eq v := by
    intro v hv
    have hterm : ∀ j : Fin M.m,
        (unifVisit M).θ j v * surplus M (profEq j) (effDist M (unifVisit M) j) v =
          (unifVisit M).θ j v * s_eq v := by
      intro j; rfl
    simp_rw [hterm, ← Finset.sum_mul, (unifVisit M).hsum v hv, one_mul]
  have hs_eq_cont : ContinuousOn s_eq (Icc M.a 1) :=
    (surplus_continuousOn M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M))
      (vs_effDist_monotoneOn (unifVisit M) (seller0 M))
      (fun x hx => effDist_nonneg (unifVisit M) (seller0 M) hx)
      (fun x hx => effDist_le_one (unifVisit M) (seller0 M) hx)).mono Icc_subset_Iic_self
  have hs_dev_cont : ContinuousOn s_dev (Icc M.a 1) :=
    (surplus_continuousOn M (SPA ρ hρ0.le hρ1.le) (effDist M θ (rivalIdx M))
      (vs_effDist_monotoneOn θ (rivalIdx M))
      (fun x hx => effDist_nonneg θ (rivalIdx M) hx)
      (fun x hx => effDist_le_one θ (rivalIdx M) hx)).mono Icc_subset_Iic_self
  have hBS1 : aggBuyerSurplus M prof θ = (M.n : ℝ) * ∫ v in M.a..1, s_dev v * M.f v := by
    unfold aggBuyerSurplus; congr 1
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le M.ha1.le] at hv; dsimp only; rw [hsum_dev v hv]
  have hBS2 : aggBuyerSurplus M profEq (unifVisit M) = (M.n : ℝ) * ∫ v in M.a..1, s_eq v * M.f v := by
    unfold aggBuyerSurplus; congr 1
    apply intervalIntegral.integral_congr
    intro v hv; rw [uIcc_of_le M.ha1.le] at hv; dsimp only; rw [hsum_eq v hv]
  have hint_dev : IntervalIntegrable (fun v => s_dev v * M.f v) volume M.a 1 :=
    ((hs_dev_cont.mul M.hf_cont).mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable
  have hint_eq : IntervalIntegrable (fun v => s_eq v * M.f v) volume M.a 1 :=
    ((hs_eq_cont.mul M.hf_cont).mono (by rw [uIcc_of_le M.ha1.le])).intervalIntegrable
  rw [show aggBuyerSurplus M (askingProfile M ρ (askingBeta M ρ e) hρ0.le hρβ hβ1) (askingVisit M ρ e) =
      aggBuyerSurplus M prof θ from rfl, hBS1, hBS2, ← mul_sub, ← intervalIntegral.integral_sub hint_dev hint_eq]
  congr 1
  have hfun : (fun v => s_dev v * M.f v - s_eq v * M.f v) =
      fun v => (s_dev v - s_eq v) * M.f v := by ext v; ring
  rw [hfun]
  have hcont_d : ContinuousOn (fun v => (s_dev v - s_eq v) * M.f v) (Icc M.a 1) :=
    (hs_dev_cont.sub hs_eq_cont).mul M.hf_cont
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_d.mono (by rw [uIcc_of_le hρa]; exact Icc_subset_Icc le_rfl hρ1.le)).intervalIntegrable)
    ((hcont_d.mono (by rw [uIcc_of_le hρ1.le]; exact Icc_subset_Icc hρa le_rfl)).intervalIntegrable)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hcont_d.mono (by rw [uIcc_of_le hρv2.le]; exact Icc_subset_Icc hρa hv21.le)).intervalIntegrable)
    ((hcont_d.mono (by rw [uIcc_of_le hv21.le]; exact Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl)).intervalIntegrable)
  have hzero_bot : ∫ v in M.a..ρ, (s_dev v - s_eq v) * M.f v = 0 := by
    have hcongr : ∫ v in M.a..ρ, (s_dev v - s_eq v) * M.f v = ∫ _ in M.a..ρ, (0 : ℝ) := by
      apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hρa] at hv
      dsimp [s_dev, s_eq]
      rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he0 heq (rivalIdx_ne_seller0 M)
          (le_trans M.ha0 hv.1) (le_trans hv.2 hρ1.le),
        surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M)
          (le_trans M.ha0 hv.1) (le_trans hv.2 hρ1.le)]
      simp [hv.2]
    rw [hcongr]; simp
  have htop_const : ∀ v ∈ Icc v₂ 1, s_dev v - s_eq v = s_dev v₂ - s_eq v₂ := by
    intro v hv
    have hA_c : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc ρ 1) :=
      (M.A_continuousOn.mono (Icc_subset_Icc hρa le_rfl)).pow _
    have hspA : ∫ u in ρ..v, M.A u ^ (M.n - 1) =
        (∫ u in ρ..v₂, M.A u ^ (M.n - 1)) + ∫ u in v₂..v, M.A u ^ (M.n - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hA_c.mono (by rw [uIcc_of_le hρv2.le]; exact Icc_subset_Icc le_rfl hv21.le)).intervalIntegrable)
        ((hA_c.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc hρv2.le hv.2)).intervalIntegrable)).symm
    dsimp [s_dev, s_eq]
    rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he0 heq (rivalIdx_ne_seller0 M)
          (le_trans hρ0.le (le_trans hρv2.le hv.1)) hv.2,
        surplus_askingVisit_rival M hρ0 hρ1 hρa he0 heq (rivalIdx_ne_seller0 M)
          (le_trans hρ0.le hρv2.le) hv21.le,
        surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M)
          (le_trans hρ0.le (le_trans hρv2.le hv.1)) hv.2,
        surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M)
          (le_trans hρ0.le hρv2.le) hv21.le]
    have h1 : ¬v₂ ≤ ρ := not_le.mpr hρv2
    have h2 : ¬v₂ ≤ askingV1 M ρ e := not_le.mpr hv1v2
    have h3 : ¬v ≤ ρ := not_le.mpr (lt_of_lt_of_le hρv2 hv.1)
    have h4 : ¬v ≤ askingV1 M ρ e := not_le.mpr (lt_of_lt_of_le hv1v2 hv.1)
    rcases eq_or_lt_of_le hv.1 with rfl | hgt
    · simp [h1, h2]
    · have h5 : ¬v ≤ askingV2 M ρ e := not_le.mpr hgt
      have h2' : askingV2 M ρ e ≤ askingV2 M ρ e := le_rfl
      simp only [h1, h2, h3, h4, h5, v₂, h2', ↓reduceIte]
      rw [hspA]; ring
  have htop_int : ∫ v in v₂..1, (s_dev v - s_eq v) * M.f v =
      (s_dev v₂ - s_eq v₂) * (1 - M.F v₂) := by
    have hcongr : ∫ v in v₂..1, (s_dev v - s_eq v) * M.f v =
        ∫ v in v₂..1, (s_dev v₂ - s_eq v₂) * M.f v := by
      apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hv21.le] at hv
      dsimp only; rw [htop_const v hv]
    rw [hcongr, intervalIntegral.integral_const_mul,
      ← M.F_sub_eq_integral (le_trans hρa hρv2.le) hv21.le le_rfl, M.hF_1]
  rw [← hsp1, hzero_bot, zero_add, ← hsp2, htop_int]

/-- Pointwise `O(e³)` bound on the low-type integral `∫_ρ^{v₂} (s_dev - s_eq) f` for BS drop. -/
private lemma asking_BS_low_integral_bound (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) {fmin : ℝ} (hfmin : 0 < fmin)
    (hf_lo : ∀ v ∈ Icc M.a 1, fmin ≤ M.f v) (hf_hi : ∃ fmax, ∀ v ∈ Icc M.a 1, M.f v ≤ fmax)
    {e : ℝ} (he : e ∈ Ioo (0 : ℝ) (qRho M ρ)) :
    |(M.n : ℝ) * (∫ v in ρ..askingV2 M ρ e,
      (surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v -
       surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v) * M.f v) / e ^ 2| ≤
      ((M.n : ℝ) * ((M.n : ℝ) - 1) * (M.m : ℝ) ^ 2 / fmin) * e := by
  obtain ⟨fmax, hf_hi'⟩ := hf_hi
  let s_eq : ℝ → ℝ := fun v =>
    surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v
  let s_dev : ℝ → ℝ := fun v =>
    surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v
  have hqpos := qRho_pos M hρa hρ1
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn := M.n_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hc := asking_coords M hρa hρ1 he.1 he.2
  rcases hc with ⟨hq1_pos, hq1_lt_q0, hq0_lt_qr, _, _, hρv1, hv1v2, hv21, _, hFv2, _, hFriv1, hFriv2, _, _, _⟩
  set v₁ := askingV1 M ρ e
  set v₂ := askingV2 M ρ e
  have hρv2 : ρ < v₂ := lt_trans hρv1 hv1v2
  have hys := askingY_spec M hρa hρ1 he.1 he.2
  have hv2_sub_ρ : v₂ - ρ ≤ (M.m : ℝ) * e / fmin := by
    have hlip := (M.F_lipschitz_bounds ⟨hρa, hρ1.le⟩ ⟨le_trans hρa hρv2.le, hv21.le⟩ hρv2.le hf_lo hf_hi').1
    rw [hFv2] at hlip
    exact (le_div_iff₀' hfmin).mpr (by nlinarith only [hlip, hm, hys.1.2])
  have hpow_le : (1 - qRho M ρ + e) ^ (M.n - 1) - (1 - qRho M ρ) ^ (M.n - 1) ≤ ((M.n : ℝ) - 1) * e := by
    have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
    have hgeom : (1 - qRho M ρ + e) ^ (M.n - 1) - (1 - qRho M ρ) ^ (M.n - 1) =
        e * ∑ i ∈ Finset.range (M.n - 1), (1 - qRho M ρ + e) ^ i * (1 - qRho M ρ) ^ (M.n - 1 - 1 - i) := by
      have := geom_sum₂_mul (1 - qRho M ρ + e) (1 - qRho M ρ) (M.n - 1)
      rw [show (1 - qRho M ρ + e) - (1 - qRho M ρ) = e by ring, mul_comm] at this
      exact this.symm
    rw [hgeom, mul_comm]
    have hx1 : 1 - qRho M ρ + e ≤ 1 := by linarith only [he.2]
    have hx0 : 0 ≤ 1 - qRho M ρ := by linarith only [qRho_le_half M hρa hρ1.le]
    have hsum : ∑ i ∈ Finset.range (M.n - 1), (1 - qRho M ρ + e) ^ i * (1 - qRho M ρ) ^ (M.n - 1 - 1 - i) ≤
        (M.n : ℝ) - 1 := by
      calc _ ≤ ∑ _i ∈ Finset.range (M.n - 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have h1 : (1 - qRho M ρ + e) ^ i ≤ 1 := pow_le_one₀ (by linarith only [hx0, he.1]) hx1
            have h2 : (1 - qRho M ρ) ^ (M.n - 1 - 1 - i) ≤ 1 := pow_le_one₀ hx0 (by linarith only [hqpos])
            calc (1 - qRho M ρ + e) ^ i * (1 - qRho M ρ) ^ (M.n - 1 - 1 - i) ≤ 1 * 1 :=
                  mul_le_mul h1 h2 (pow_nonneg hx0 _) zero_le_one
              _ = 1 := one_mul 1
        _ = (M.n : ℝ) - 1 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hcast]
    exact mul_le_mul_of_nonneg_right hsum he.1.le
  have hs_pt : ∀ v ∈ Icc ρ v₂, |s_dev v - s_eq v| ≤ ((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2 := by
    intro v hv
    have hv1' : v ≤ 1 := le_trans hv.2 hv21.le
    have hv0' : 0 ≤ v := le_trans hρ0.le hv.1
    have hA_bds : ∀ u ∈ Icc ρ v, 1 - qRho M ρ ≤ M.A u ∧ M.A u ≤ 1 - qRho M ρ + e := by
      intro u hu
      have hu_mem : u ∈ Icc M.a 1 := ⟨le_trans hρa hu.1, le_trans hu.2 hv1'⟩
      have hF1 := M.F_strictMonoOn.monotoneOn ⟨hρa, hρ1.le⟩ hu_mem hu.1
      have hF2 := M.F_strictMonoOn.monotoneOn hu_mem ⟨le_trans hρa hρv2.le, hv21.le⟩ (le_trans hu.2 hv.2)
      rw [hFv2] at hF2
      unfold Market.A qRho
      have d1 := div_le_div_of_nonneg_right (by linarith only [hF1] : 1 - M.F u ≤ 1 - M.F ρ) hm.le
      have d2 : (M.F u - M.F ρ) / (M.m : ℝ) ≤ e := by rw [div_le_iff₀ hm]; nlinarith only [hF2, hm, hys.1.2]
      have hrew : (1 - (1 - M.F u) / (M.m : ℝ)) - (1 - (1 - M.F ρ) / (M.m : ℝ)) =
          (M.F u - M.F ρ) / (M.m : ℝ) := by ring
      exact ⟨by linarith only [d1], by linarith only [d2, hrew]⟩
    have hseq_bds : (v - ρ) * (1 - qRho M ρ) ^ (M.n - 1) ≤ s_eq v ∧
        s_eq v ≤ (v - ρ) * (1 - qRho M ρ + e) ^ (M.n - 1) := by
      dsimp [s_eq]; rw [surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M) hv0' hv1']
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · simp
      · simp only [not_le.mpr hgt, ↓reduceIte]
        have hA_c : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc ρ v) :=
          (M.A_continuousOn.mono (Icc_subset_Icc hρa hv1')).pow _
        have hA_int : IntervalIntegrable (fun u => M.A u ^ (M.n - 1)) volume ρ v :=
          (hA_c.mono (by rw [uIcc_of_le hv.1])).intervalIntegrable
        have hc_lo : (v - ρ) * (1 - qRho M ρ) ^ (M.n - 1) = ∫ _ in ρ..v, (1 - qRho M ρ) ^ (M.n - 1) ∂volume := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hc_hi : (v - ρ) * (1 - qRho M ρ + e) ^ (M.n - 1) = ∫ _ in ρ..v, (1 - qRho M ρ + e) ^ (M.n - 1) ∂volume := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        refine ⟨?_, ?_⟩
        · rw [hc_lo]
          exact intervalIntegral.integral_mono_on hv.1 intervalIntegrable_const hA_int
            (fun u hu => pow_le_pow_left₀ (by linarith only [qRho_le_half M hρa hρ1.le]) (hA_bds u hu).1 _)
        · rw [hc_hi]
          exact intervalIntegral.integral_mono_on hv.1 hA_int intervalIntegrable_const
            (fun u hu => pow_le_pow_left₀ (by linarith only [qRho_le_half M hρa hρ1.le, (hA_bds u hu).1]) (hA_bds u hu).2 _)
    have hsdev_bds : (v - ρ) * (1 - qRho M ρ) ^ (M.n - 1) ≤ s_dev v ∧
        s_dev v ≤ (v - ρ) * (1 - qRho M ρ + e) ^ (M.n - 1) := by
      dsimp [s_dev]
      rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he.1 he.2 (rivalIdx_ne_seller0 M) hv0' hv1']
      have hq1_le : 1 - askingQ1 M ρ e ≤ 1 - qRho M ρ + e := by unfold askingQ1; linarith only [hys.1.2]
      have hbarx_lo : (1 - qRho M ρ) ^ (M.n - 1) ≤ askingBarX M ρ e := by
        unfold askingBarX
        exact pow_le_pow_left₀ (by linarith only [qRho_le_half M hρa hρ1.le]) (by linarith only [hq0_lt_qr]) _
      have hbarx_hi : askingBarX M ρ e ≤ (1 - qRho M ρ + e) ^ (M.n - 1) := by
        unfold askingBarX
        exact pow_le_pow_left₀ (by linarith only [hq0_lt_qr, qRho_le_half M hρa hρ1.le]) (by linarith only [hq1_lt_q0, hq1_le]) _
      split_ifs with h1 h2 h3
      · have : v = ρ := le_antisymm h1 hv.1; subst this; simp
      · exact ⟨mul_le_mul_of_nonneg_left hbarx_lo (sub_nonneg.mpr hv.1),
               mul_le_mul_of_nonneg_left hbarx_hi (sub_nonneg.mpr hv.1)⟩
      · push Not at h1 h2
        have hFriv_c : ContinuousOn (fun u => askingFriv M ρ e u ^ (M.n - 1)) (Icc v₁ v) := by
          have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv1')
          unfold askingFriv; fun_prop
        have hFriv_int : IntervalIntegrable (fun u => askingFriv M ρ e u ^ (M.n - 1)) volume v₁ v :=
          (hFriv_c.mono (by rw [uIcc_of_le h2.le])).intervalIntegrable
        have hF_bds : ∀ u ∈ Icc v₁ v, 1 - qRho M ρ ≤ askingFriv M ρ e u ∧ askingFriv M ρ e u ≤ 1 - qRho M ρ + e := by
          intro u hu
          have hu_mem : u ∈ Icc M.a 1 := ⟨le_trans hρa (le_trans hρv1.le hu.1), le_trans hu.2 hv1'⟩
          have hF1 := M.F_strictMonoOn.monotoneOn ⟨le_trans hρa hρv1.le, le_trans hv1v2.le hv21.le⟩ hu_mem hu.1
          have hF2 := M.F_strictMonoOn.monotoneOn hu_mem ⟨le_trans hρa hρv2.le, hv21.le⟩ (le_trans hu.2 hv.2)
          have hlo : 1 - askingQ0 M ρ e ≤ askingFriv M ρ e u := by
            rw [← hFriv1]; unfold askingFriv
            have := div_le_div_of_nonneg_right (by linarith only [hF1] : M.F v₂ - M.F u ≤ M.F v₂ - M.F v₁) hm1.le
            linarith only [this]
          have hhi : askingFriv M ρ e u ≤ 1 - askingQ1 M ρ e := by
            unfold askingFriv
            have hsub : 0 ≤ (M.F (askingV2 M ρ e) - M.F u) / ((M.m : ℝ) - 1) :=
              div_nonneg (sub_nonneg.mpr hF2) hm1.le
            linarith only [hsub]
          exact ⟨by linarith only [hlo, hq0_lt_qr], le_trans hhi hq1_le⟩
        have hint_lo : (v - v₁) * (1 - qRho M ρ) ^ (M.n - 1) ≤ ∫ u in v₁..v, askingFriv M ρ e u ^ (M.n - 1) := by
          have hc' : (v - v₁) * (1 - qRho M ρ) ^ (M.n - 1) = ∫ _ in v₁..v, (1 - qRho M ρ) ^ (M.n - 1) ∂volume := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [hc']
          exact intervalIntegral.integral_mono_on h2.le intervalIntegrable_const hFriv_int
            (fun u hu => pow_le_pow_left₀ (by linarith only [qRho_le_half M hρa hρ1.le]) (hF_bds u hu).1 _)
        have hint_hi : ∫ u in v₁..v, askingFriv M ρ e u ^ (M.n - 1) ≤ (v - v₁) * (1 - qRho M ρ + e) ^ (M.n - 1) := by
          have hc' : (v - v₁) * (1 - qRho M ρ + e) ^ (M.n - 1) = ∫ _ in v₁..v, (1 - qRho M ρ + e) ^ (M.n - 1) ∂volume := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [hc']
          exact intervalIntegral.integral_mono_on h2.le hFriv_int intervalIntegrable_const
            (fun u hu => pow_le_pow_left₀ (by linarith only [qRho_le_half M hρa hρ1.le, (hF_bds u hu).1]) (hF_bds u hu).2 _)
        exact ⟨by nlinarith only [hρv1, hbarx_lo, hint_lo], by nlinarith only [hρv1, hbarx_hi, hint_hi]⟩
      · exact absurd hv.2 h3
    have hdiff_le : |s_dev v - s_eq v| ≤ (v - ρ) * ((1 - qRho M ρ + e) ^ (M.n - 1) - (1 - qRho M ρ) ^ (M.n - 1)) := by
      rw [abs_le]; constructor <;> linarith only [hseq_bds.1, hseq_bds.2, hsdev_bds.1, hsdev_bds.2]
    calc |s_dev v - s_eq v|
        ≤ (v - ρ) * ((1 - qRho M ρ + e) ^ (M.n - 1) - (1 - qRho M ρ) ^ (M.n - 1)) := hdiff_le
      _ ≤ (v - ρ) * (((M.n : ℝ) - 1) * e) := mul_le_mul_of_nonneg_left hpow_le (sub_nonneg.mpr hv.1)
      _ ≤ (v₂ - ρ) * (((M.n : ℝ) - 1) * e) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hv.2 ρ) (mul_nonneg hn1.le he.1.le)
      _ ≤ ((M.m : ℝ) * e / fmin) * (((M.n : ℝ) - 1) * e) :=
          mul_le_mul_of_nonneg_right hv2_sub_ρ (mul_nonneg hn1.le he.1.le)
      _ = ((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2 := by ring
  have hs_eq_c : ContinuousOn s_eq (Icc ρ v₂) :=
    (surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx)
      (fun x hx => effDist_le_one _ _ hx)).mono (fun x hx => le_trans hx.2 hv21.le)
  have hs_dev_c : ContinuousOn s_dev (Icc ρ v₂) :=
    (surplus_continuousOn M _ _ (vs_effDist_monotoneOn _ _) (fun x hx => effDist_nonneg _ _ hx)
      (fun x hx => effDist_le_one _ _ hx)).mono (fun x hx => le_trans hx.2 hv21.le)
  have hint_val : |∫ v in ρ..v₂, (s_dev v - s_eq v) * M.f v| ≤
      ((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2 * ((M.m : ℝ) * e) := by
    calc |∫ v in ρ..v₂, (s_dev v - s_eq v) * M.f v|
        ≤ ∫ v in ρ..v₂, |(s_dev v - s_eq v) * M.f v| :=
          intervalIntegral.abs_integral_le_integral_abs hρv2.le
      _ ≤ ∫ v in ρ..v₂, (((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2) * M.f v := by
          apply intervalIntegral.integral_mono_on hρv2.le
            ((((hs_dev_c.sub hs_eq_c).mul (M.hf_cont.mono (Icc_subset_Icc hρa hv21.le))).abs).mono
              (by rw [uIcc_of_le hρv2.le])).intervalIntegrable
            ((continuousOn_const.mul (M.hf_cont.mono (Icc_subset_Icc hρa hv21.le))).mono
              (by rw [uIcc_of_le hρv2.le])).intervalIntegrable
          intro v hv
          dsimp only [Pi.mul_apply, Pi.sub_apply]
          rw [abs_mul, abs_of_pos (M.hf_pos v ⟨le_trans hρa hv.1, le_trans hv.2 hv21.le⟩)]
          exact mul_le_mul_of_nonneg_right (hs_pt v hv)
            (M.hf_pos v ⟨le_trans hρa hv.1, le_trans hv.2 hv21.le⟩).le
      _ = (((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2) * (M.F v₂ - M.F ρ) := by
          rw [intervalIntegral.integral_const_mul, ← M.F_sub_eq_integral hρa hρv2.le hv21.le]
      _ ≤ (((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2) * ((M.m : ℝ) * e) := by
          rw [hFv2]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [hm, hys.1.2]) (by positivity)
  have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he.1
  rw [abs_div, abs_mul, abs_of_pos hn, abs_of_pos he2_pos]
  calc (M.n : ℝ) * |∫ v in ρ..v₂, (s_dev v - s_eq v) * M.f v| / e ^ 2
      ≤ (M.n : ℝ) * (((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2 * ((M.m : ℝ) * e)) / e ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hint_val hn.le) he2_pos.le
    _ = ((M.n : ℝ) * ((M.n : ℝ) - 1) * (M.m : ℝ) ^ 2 / fmin) * e := by
        rw [show (M.n : ℝ) * (((M.n : ℝ) - 1) * ((M.m : ℝ) / fmin) * e ^ 2 * ((M.m : ℝ) * e)) =
          (((M.n : ℝ) * ((M.n : ℝ) - 1) * (M.m : ℝ) ^ 2 / fmin) * e) * e ^ 2 by ring,
          mul_div_cancel_right₀ _ he2_pos.ne']

/-- Quadratic limit of aggregate buyer-surplus drop `(BS_dev - BS_eq) / e²` as `e → 0⁺`. -/
private lemma asking_BS_tendsto (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) :
    let profEq : Fin M.m → HierarchicalMech := fun _ => SPA ρ hρ0.le hρ1.le
    let BS_eq : ℝ := aggBuyerSurplus M profEq (unifVisit M)
    Tendsto (fun e =>
        (if h : 0 < e ∧ e < qRho M ρ then
          have hc := asking_coords M hρa hρ1 h.1 h.2
          aggBuyerSurplus M (askingProfile M ρ (askingBeta M ρ e) hρ0.le
            (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le))
            (askingVisit M ρ e) - BS_eq
        else 0) / e ^ 2)
      (𝓝[>] 0)
      (nhds (-((M.n : ℝ) * ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
        (((M.m : ℝ) - 1) * (1 - M.F ρ) / (8 * (M.m : ℝ) * M.f ρ))))) := by
  intro profEq BS_eq
  let s_eq : ℝ → ℝ := fun v =>
    surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v
  let s_dev : ℝ → ℝ → ℝ := fun e v =>
    surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v
  have hqpos := qRho_pos M hρa hρ1
  obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
  obtain ⟨fmax, _, hf_hi⟩ := M.exists_f_max
  have hhigh_lim := asking_high_surplus_drop_tendsto M hρ0 hρ1 hρa
  have hFv2_lim : Tendsto (fun e => 1 - M.F (askingV2 M ρ e)) (𝓝[>] 0) (nhds (1 - M.F ρ)) := by
    have h1 : Tendsto (fun e => M.F (askingV2 M ρ e)) (𝓝[>] 0) (nhds (M.F ρ)) := by
      have hF_at := M.F_continuousOn ρ ⟨hρa, hρ1.le⟩
      have hv2_in : Tendsto (askingV2 M ρ) (𝓝[>] 0) (𝓝[Icc M.a 1] ρ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨askingV2_tendsto M hρa hρ1, ?_⟩
        filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
        have hc := asking_coords M hρa hρ1 he.1 he.2
        exact ⟨le_trans hρa (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1).le, hc.2.2.2.2.2.2.2.1.le⟩
      exact hF_at.tendsto.comp hv2_in
    exact tendsto_const_nhds.sub h1
  have hmain : Tendsto (fun e => (M.n : ℝ) * ((s_dev e (askingV2 M ρ e) - s_eq (askingV2 M ρ e)) / e ^ 2) *
      (1 - M.F (askingV2 M ρ e))) (𝓝[>] 0)
      (nhds (-((M.n : ℝ) * ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
        (((M.m : ℝ) - 1) * (1 - M.F ρ) / (8 * (M.m : ℝ) * M.f ρ))))) := by
    have h := ((hhigh_lim.neg).const_mul (M.n : ℝ)).mul hFv2_lim
    convert h using 1
    · ext e; ring
    · ring
  have hlow_zero : Tendsto (fun e => (M.n : ℝ) * (∫ v in ρ..askingV2 M ρ e, (s_dev e v - s_eq v) * M.f v) / e ^ 2)
      (𝓝[>] 0) (nhds 0) := by
    have h0 : Tendsto (fun e => ((M.n : ℝ) * ((M.n : ℝ) - 1) * (M.m : ℝ) ^ 2 / fmin) * e) (𝓝[>] 0) (nhds 0) := by
      have hid : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa [mul_zero] using hid.const_mul ((M.n : ℝ) * ((M.n : ℝ) - 1) * (M.m : ℝ) ^ 2 / fmin)
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
    rw [Real.norm_eq_abs]
    exact asking_BS_low_integral_bound M hρ0 hρ1 hρa hfmin hf_lo ⟨fmax, hf_hi⟩ he
  have hsum := hlow_zero.add hmain
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
  simp only [he.1, he.2, and_self, ↓reduceDIte]
  have hc := asking_coords M hρa hρ1 he.1 he.2
  rw [asking_BS_diff M hρ0 hρ1 hρa he.1 he.2 (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le)]
  ring

/-- Global strict welfare drop `W_dev < W_eq` for every asking-price deviation `e ∈ (0, q_ρ)`. -/
private lemma asking_welfare_drop (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) {e : ℝ} (he0 : 0 < e) (heq : e < qRho M ρ)
    (hρβ : ρ < askingBeta M ρ e) (hβ1 : askingBeta M ρ e ≤ 1) :
    let profEq : Fin M.m → HierarchicalMech := fun _ => SPA ρ hρ0.le hρ1.le
    totalWelfare M (askingProfile M ρ (askingBeta M ρ e) hρ0.le hρβ hβ1) (askingVisit M ρ e) <
      totalWelfare M profEq (unifVisit M) := by
  intro profEq
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn := M.n_pos_real
  have hc := asking_coords M hρa hρ1 he0 heq
  rcases hc with ⟨hq1_pos, hq1_lt_q0, hq0_lt_qr, hqr_lt_t0, ht0_lt1,
    hρv1, hv1v2, hv21, hFv1, hFv2, hAv2, hFriv1, hFriv2, hbarx, hv1β, hβv2⟩
  set β := askingBeta M ρ e
  set v₁ := askingV1 M ρ e
  set v₂ := askingV2 M ρ e
  set q₁ := askingQ1 M ρ e
  set q₀ := askingQ0 M ρ e
  set t₀ := askingT0 M ρ e
  set prof := askingProfile M ρ β hρ0.le hρβ hβ1
  set θ := askingVisit M ρ e
  have hρv2 : ρ < v₂ := lt_trans hρv1 hv1v2
  have hW_eq_form : ∀ j : Fin M.m,
      (M.n : ℝ) * ∫ v in M.a..1, v * alloc M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) j) v *
        (unifVisit M).θ j v * M.f v =
      ρ * (1 - effDist M (unifVisit M) j ρ ^ M.n) +
        ∫ v in ρ..1, (1 - effDist M (unifVisit M) j v ^ M.n) := by
    intro j
    have hcongr_aρ : ∀ v ∈ Ioo M.a ρ,
        v * alloc M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) j) v * (unifVisit M).θ j v * M.f v = 0 := by
      intro v hv; unfold alloc SPA; dsimp; simp [hv.2]
    have hcongr_ρ1 : ∀ v ∈ Ioo ρ 1,
        v * alloc M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) j) v * (unifVisit M).θ j v * M.f v =
        v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v := by
      intro v hv
      rw [alloc_SPA_unif M hρ0.le hρ1.le hρa j hv.2.le]
      simp only [not_lt.mpr hv.1.le, ↓reduceIte]; rfl
    have hcont_ρ1 : ContinuousOn (fun v => v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v) (Icc ρ 1) :=
      ((continuousOn_id.mul ((M.A_continuousOn.mono (Icc_subset_Icc hρa le_rfl)).pow _)).mul continuousOn_const).mul
        (M.hf_cont.mono (Icc_subset_Icc hρa le_rfl))
    have hi1 : IntervalIntegrable (fun v => v * alloc M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) j) v *
        (unifVisit M).θ j v * M.f v) volume M.a ρ :=
      (intervalIntegrable_congr_Ioo hρa hcongr_aρ).mpr intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun v => v * alloc M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) j) v *
        (unifVisit M).θ j v * M.f v) volume ρ 1 :=
      (intervalIntegrable_congr_Ioo hρ1.le hcongr_ρ1).mpr
        (hcont_ρ1.mono (by rw [uIcc_of_le hρ1.le])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral_congr_Ioo hρa hcongr_aρ, intervalIntegral.integral_zero, zero_add,
      intervalIntegral_congr_Ioo hρ1.le hcongr_ρ1]
    have hibp := welfare_SPA_piece_ibp M hρa hρ1.le le_rfl (c := 1 / (M.m : ℝ))
      (M.A_continuousOn.mono (Icc_subset_Icc hρa le_rfl))
      (fun v hv => by
        have h := M.A_deriv_open ⟨lt_of_le_of_lt hρa hv.1, hv.2⟩
        convert h using 1; ring)
    rw [hibp, show M.A 1 = 1 by unfold Market.A; rw [M.hF_1]; ring, one_pow, one_mul,
      effDist_unif M j ⟨hρa, hρ1.le⟩]
    have hcongr_pot : ∫ v in ρ..1, (1 - effDist M (unifVisit M) j v ^ M.n) =
        (1 - ρ) - ∫ v in ρ..1, M.A v ^ M.n := by
      have h1 : ∫ v in ρ..1, (1 - effDist M (unifVisit M) j v ^ M.n) =
          ∫ v in ρ..1, (1 - M.A v ^ M.n) := by
        apply intervalIntegral.integral_congr; intro v hv; rw [uIcc_of_le hρ1.le] at hv
        dsimp only; rw [effDist_unif M j ⟨le_trans hρa hv.1, hv.2⟩]
      have hAn_int : IntervalIntegrable (fun v => M.A v ^ M.n) volume ρ 1 :=
        (((M.A_continuousOn.mono (Icc_subset_Icc hρa le_rfl)).pow M.n).mono (by rw [uIcc_of_le hρ1.le])).intervalIntegrable
      rw [h1, intervalIntegral.integral_sub intervalIntegrable_const hAn_int,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [hcongr_pot]; ring
  have hW_eq_tot : totalWelfare M profEq (unifVisit M) =
      ρ * (∑ j : Fin M.m, (1 - effDist M (unifVisit M) j ρ ^ M.n)) +
      potential M (fun _ => ρ) (unifVisit M) := by
    dsimp [totalWelfare, profEq]
    simp_rw [hW_eq_form, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hW_dev_riv : ∀ j : Fin M.m, j ≠ seller0 M →
      (M.n : ℝ) * ∫ v in M.a..1, v * alloc M (prof j) (effDist M θ j) v * θ.θ j v * M.f v =
      ρ * (1 - effDist M θ j ρ ^ M.n) + ∫ v in ρ..1, (1 - effDist M θ j v ^ M.n) := by
    intro j hj
    have hpj : prof j = SPA ρ hρ0.le (le_trans hρβ.le hβ1) := by simp [prof, askingProfile, hj]
    rw [hpj]
    let g : ℝ → ℝ := fun v => v * alloc M (SPA ρ hρ0.le (le_trans hρβ.le hβ1)) (effDist M θ j) v * θ.θ j v * M.f v
    have h_aρ : ∀ v ∈ Ioo M.a ρ, g v = 0 := by
      intro v hv; dsimp [g]; unfold alloc SPA; dsimp; simp [hv.2]
    have h_ρv1 : ∀ v ∈ Ioo ρ v₁, g v = 0 := by
      intro v hv; dsimp [g]
      have hθ0 : θ.θ j v = 0 := by
        dsimp [θ]; unfold askingVisit; dsimp
        have h1 : ρ ≤ v ∧ v ≤ askingV1 M ρ e := ⟨hv.1.le, hv.2.le⟩
        simp [hj, h1]
      rw [hθ0, mul_zero, zero_mul]
    have h_v1v2 : ∀ v ∈ Ioo v₁ v₂, g v =
        v * askingFriv M ρ e v ^ (M.n - 1) * (1 / ((M.m : ℝ) - 1)) * M.f v := by
      intro v hv; dsimp [g]; unfold alloc SPA; dsimp
      simp only [not_lt.mpr (le_trans hρv1.le hv.1.le), ↓reduceIte]
      rw [effDist_askingVisit_rival M hρa hρ1 he0 heq hj (le_trans hρv1.le hv.1.le) (le_trans hv.2.le hv21.le)]
      have h1 : ¬v ≤ askingV1 M ρ e := not_le.mpr hv.1
      have h2 : v ≤ askingV2 M ρ e := hv.2.le
      simp only [h1, h2, ↓reduceIte]
      have hθj : θ.θ j v = 1 / ((M.m : ℝ) - 1) := by
        dsimp [θ]; unfold askingVisit; dsimp
        have ha : ¬(ρ ≤ v ∧ v ≤ askingV1 M ρ e) := fun h => by linarith [h.2, hv.1]
        have hb : askingV1 M ρ e < v ∧ v < askingV2 M ρ e := hv
        simp [hj, ha, hb]
      rw [hθj]
    have h_v21 : ∀ v ∈ Ioo v₂ 1, g v = v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v := by
      intro v hv; dsimp [g]; unfold alloc SPA; dsimp
      simp only [not_lt.mpr (le_trans hρv2.le hv.1.le), ↓reduceIte]
      rw [effDist_askingVisit_rival M hρa hρ1 he0 heq hj (le_trans hρv2.le hv.1.le) hv.2.le]
      have h1 : ¬v ≤ askingV1 M ρ e := not_le.mpr (lt_trans hv1v2 hv.1)
      have h2 : ¬v ≤ askingV2 M ρ e := not_le.mpr hv.1
      simp only [h1, h2, ↓reduceIte]
      have hθj : θ.θ j v = 1 / (M.m : ℝ) := by
        dsimp [θ]; unfold askingVisit; dsimp
        have ha : ¬(ρ ≤ v ∧ v ≤ askingV1 M ρ e) := fun h => by linarith [h.2, hv1v2, hv.1]
        have hb : ¬(askingV1 M ρ e < v ∧ v < askingV2 M ρ e) := fun h => by linarith [h.2, hv.1]
        simp [ha, hb]
      rw [hθj]
    have hFriv_c : ContinuousOn (askingFriv M ρ e) (Icc v₁ v₂) := by
      have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le)
      unfold askingFriv; fun_prop
    have hc12 : ContinuousOn (fun v => v * askingFriv M ρ e v ^ (M.n - 1) * (1 / ((M.m : ℝ) - 1)) * M.f v) (Icc v₁ v₂) :=
      ((continuousOn_id.mul (hFriv_c.pow _)).mul continuousOn_const).mul
        (M.hf_cont.mono (Icc_subset_Icc (le_trans hρa hρv1.le) hv21.le))
    have hc21 : ContinuousOn (fun v => v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v) (Icc v₂ 1) :=
      ((continuousOn_id.mul ((M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl)).pow _)).mul
        continuousOn_const).mul (M.hf_cont.mono (Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl))
    have hi1 : IntervalIntegrable g volume M.a ρ := (intervalIntegrable_congr_Ioo hρa h_aρ).mpr intervalIntegrable_const
    have hi2 : IntervalIntegrable g volume ρ v₁ := (intervalIntegrable_congr_Ioo hρv1.le h_ρv1).mpr intervalIntegrable_const
    have hi3 : IntervalIntegrable g volume v₁ v₂ :=
      (intervalIntegrable_congr_Ioo hv1v2.le h_v1v2).mpr (hc12.mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable
    have hi4 : IntervalIntegrable g volume v₂ 1 :=
      (intervalIntegrable_congr_Ioo hv21.le h_v21).mpr (hc21.mono (by rw [uIcc_of_le hv21.le])).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4
    have hsp' := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hsp'' := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hLHS : (M.n : ℝ) * ∫ v in M.a..1, g v =
        ((M.n : ℝ) * ∫ v in v₁..v₂, v * askingFriv M ρ e v ^ (M.n - 1) * (1 / ((M.m : ℝ) - 1)) * M.f v) +
        ((M.n : ℝ) * ∫ v in v₂..1, v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v) := by
      rw [← hsp, ← hsp', ← hsp'', intervalIntegral_congr_Ioo hρa h_aρ,
        intervalIntegral_congr_Ioo hρv1.le h_ρv1, intervalIntegral_congr_Ioo hv1v2.le h_v1v2,
        intervalIntegral_congr_Ioo hv21.le h_v21, intervalIntegral.integral_zero, intervalIntegral.integral_zero]
      ring
    have hibp12 := welfare_SPA_piece_ibp M (le_trans hρa hρv1.le) hv1v2.le hv21.le
      (c := 1 / ((M.m : ℝ) - 1)) hFriv_c (fun v hv => by
        have hv_open : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt (le_trans hρa hρv1.le) hv.1, lt_trans hv.2 hv21⟩
        unfold askingFriv
        have h := (((M.hF_deriv_open v hv_open).const_sub (M.F v₂)).div_const ((M.m : ℝ) - 1)).const_sub (1 - q₁)
        convert h using 1; ring)
    have hibp21 := welfare_SPA_piece_ibp M (le_trans hρa hρv2.le) hv21.le le_rfl
      (c := 1 / (M.m : ℝ)) (M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl))
      (fun v hv => by
        have h := M.A_deriv_open ⟨lt_of_le_of_lt (le_trans hρa hρv2.le) hv.1, hv.2⟩
        convert h using 1; ring)
    have hFj_cont : ContinuousOn (fun v => effDist M θ j v ^ M.n) (Icc ρ 1) :=
      ((effDist_continuousOn θ j).mono Icc_subset_Iic_self).pow M.n
    have hpot_split : ∫ v in ρ..1, (1 - effDist M θ j v ^ M.n) =
        (1 - ρ) - ((v₁ - ρ) * (1 - q₀) ^ M.n +
          (∫ v in v₁..v₂, askingFriv M ρ e v ^ M.n) + ∫ v in v₂..1, M.A v ^ M.n) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hFj_cont.mono (by rw [uIcc_of_le hρ1.le])).intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      congr 1
      have hp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hFj_cont.mono (by rw [uIcc_of_le hρv1.le]; exact Icc_subset_Icc le_rfl (le_trans hv1v2.le hv21.le))).intervalIntegrable)
        ((hFj_cont.mono (by rw [uIcc_of_le hv1v2.le]; exact Icc_subset_Icc hρv1.le hv21.le)).intervalIntegrable)
      have hp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hFj_cont.mono (by rw [uIcc_of_le hρv2.le]; exact Icc_subset_Icc le_rfl hv21.le)).intervalIntegrable)
        ((hFj_cont.mono (by rw [uIcc_of_le hv21.le]; exact Icc_subset_Icc hρv2.le le_rfl)).intervalIntegrable)
      have hc1 : ∫ v in ρ..v₁, effDist M θ j v ^ M.n = (v₁ - ρ) * (1 - q₀) ^ M.n := by
        rw [intervalIntegral_congr_Ioo hρv1.le (g := fun _ => (1 - q₀) ^ M.n) (fun v hv => by
          rw [effDist_askingVisit_rival M hρa hρ1 he0 heq hj hv.1.le (le_trans hv.2.le (le_trans hv1v2.le hv21.le))]
          simp only [show v ≤ askingV1 M ρ e from hv.2.le, ↓reduceIte]; rfl),
          intervalIntegral.integral_const, smul_eq_mul]
      have hc2 : ∫ v in v₁..v₂, effDist M θ j v ^ M.n = ∫ v in v₁..v₂, askingFriv M ρ e v ^ M.n :=
        intervalIntegral_congr_Ioo hv1v2.le (fun v hv => by
          rw [effDist_askingVisit_rival M hρa hρ1 he0 heq hj (le_trans hρv1.le hv.1.le) (le_trans hv.2.le hv21.le)]
          simp only [show ¬v ≤ askingV1 M ρ e from not_le.mpr hv.1,
            show v ≤ askingV2 M ρ e from hv.2.le, ↓reduceIte])
      have hc3 : ∫ v in v₂..1, effDist M θ j v ^ M.n = ∫ v in v₂..1, M.A v ^ M.n :=
        intervalIntegral_congr_Ioo hv21.le (fun v hv => by
          rw [effDist_askingVisit_rival M hρa hρ1 he0 heq hj (le_trans hρv2.le hv.1.le) hv.2.le]
          simp only [show ¬v ≤ askingV1 M ρ e from not_le.mpr (lt_trans hv1v2 hv.1),
            show ¬v ≤ askingV2 M ρ e from not_le.mpr hv.1, ↓reduceIte])
      linarith
    have hFj_ρ : effDist M θ j ρ = 1 - q₀ := by
      rw [effDist_askingVisit_rival M hρa hρ1 he0 heq hj le_rfl hρ1.le]
      simp only [show ρ ≤ askingV1 M ρ e from hρv1.le, ↓reduceIte]; rfl
    change (M.n : ℝ) * ∫ v in M.a..1, g v = _
    rw [hLHS, hibp12, hibp21, hpot_split, hFj_ρ, hFriv1, hFriv2, hAv2,
      show M.A 1 = 1 by unfold Market.A; rw [M.hF_1]; ring, one_pow, one_mul]
    ring
  have hW_dev_0 :
      (M.n : ℝ) * ∫ v in M.a..1, v * alloc M (prof (seller0 M)) (effDist M θ (seller0 M)) v *
        θ.θ (seller0 M) v * M.f v <
      ρ * (1 - effDist M θ (seller0 M) ρ ^ M.n) + ∫ v in ρ..1, (1 - effDist M θ (seller0 M) v ^ M.n) := by
    have hp0 : prof (seller0 M) = askingMech ρ β hρ0.le hρβ hβ1 := by simp [prof, askingProfile]
    rw [hp0]
    let g : ℝ → ℝ := fun v => v * alloc M (askingMech ρ β hρ0.le hρβ hβ1) (effDist M θ (seller0 M)) v *
      θ.θ (seller0 M) v * M.f v
    let F₀ : ℝ → ℝ := fun v => 1 - q₁ - (M.F v₁ - M.F v)
    have hF0_ρ_eff : effDist M θ (seller0 M) ρ = 1 - t₀ := by
      rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq le_rfl hρ1.le]
      simp only [show ρ ≤ askingV1 M ρ e from hρv1.le, ↓reduceIte]; rw [hFv1]; dsimp [t₀]; unfold askingT0; ring
    have hF0_β_eff : effDist M θ (seller0 M) β = 1 - q₁ := by
      rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq hρβ.le hβ1]
      simp only [show ¬β ≤ askingV1 M ρ e from not_le.mpr hv1β,
        show β ≤ askingV2 M ρ e from hβv2.le, ↓reduceIte]; rfl
    have h_aρ : ∀ v ∈ Ioo M.a ρ, g v = 0 := by
      intro v hv; dsimp [g]; unfold alloc askingMech; dsimp; simp [hv.2]
    have h_ρv1 : ∀ v ∈ Ioo ρ v₁, g v = v * askingBarX M ρ e * M.f v := by
      intro v hv; dsimp [g]; unfold alloc askingMech; dsimp
      simp only [not_lt.mpr hv.1.le, hv.1, lt_trans hv.2 hv1β, and_self, decide_true,
        List.find?_cons_of_pos, ↓reduceIte]
      rw [hF0_ρ_eff, hF0_β_eff, ← hbarx]
      have hθ1 : θ.θ (seller0 M) v = 1 := by
        dsimp [θ]; unfold askingVisit; dsimp
        have h1 : ρ ≤ v ∧ v ≤ askingV1 M ρ e := ⟨hv.1.le, hv.2.le⟩
        simp [h1]
      rw [hθ1]; ring
    have h_v1v2 : ∀ v ∈ Ioo v₁ v₂, g v = 0 := by
      intro v hv; dsimp [g]
      have hθ0 : θ.θ (seller0 M) v = 0 := by
        dsimp [θ]; unfold askingVisit; dsimp
        have ha : ¬(ρ ≤ v ∧ v ≤ askingV1 M ρ e) := fun h => by linarith [h.2, hv.1]
        have hb : askingV1 M ρ e < v ∧ v < askingV2 M ρ e := hv
        simp [ha, hb]
      rw [hθ0, mul_zero, zero_mul]
    have h_v21 : ∀ v ∈ Ioo v₂ 1, g v = v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v := by
      intro v hv; dsimp [g]; unfold alloc askingMech; dsimp
      have hnot1 : ¬v < ρ := not_lt.mpr (le_trans hρv2.le hv.1.le)
      have hnot2 : ¬(ρ < v ∧ v < β) := fun h => by linarith [h.2, hβv2, hv.1]
      simp only [hnot1, hnot2, decide_false, List.find?_cons_of_neg, List.find?_nil,
        Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq (le_trans hρv2.le hv.1.le) hv.2.le]
      simp only [show ¬v ≤ askingV1 M ρ e from not_le.mpr (lt_trans hv1v2 hv.1),
        show ¬v ≤ askingV2 M ρ e from not_le.mpr hv.1, ↓reduceIte]
      have hθm : θ.θ (seller0 M) v = 1 / (M.m : ℝ) := by
        dsimp [θ]; unfold askingVisit; dsimp
        have ha : ¬(ρ ≤ v ∧ v ≤ askingV1 M ρ e) := fun h => by linarith [h.2, hv1v2, hv.1]
        have hb : ¬(askingV1 M ρ e < v ∧ v < askingV2 M ρ e) := fun h => by linarith [h.2, hv.1]
        simp [ha, hb]
      rw [hθm]
    have hc01 : ContinuousOn (fun v => v * askingBarX M ρ e * M.f v) (Icc ρ v₁) :=
      (continuousOn_id.mul continuousOn_const).mul (M.hf_cont.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le)))
    have hc21 : ContinuousOn (fun v => v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v) (Icc v₂ 1) :=
      ((continuousOn_id.mul ((M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl)).pow _)).mul
        continuousOn_const).mul (M.hf_cont.mono (Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl))
    have hi1 : IntervalIntegrable g volume M.a ρ := (intervalIntegrable_congr_Ioo hρa h_aρ).mpr intervalIntegrable_const
    have hi2 : IntervalIntegrable g volume ρ v₁ :=
      (intervalIntegrable_congr_Ioo hρv1.le h_ρv1).mpr (hc01.mono (by rw [uIcc_of_le hρv1.le])).intervalIntegrable
    have hi3 : IntervalIntegrable g volume v₁ v₂ := (intervalIntegrable_congr_Ioo hv1v2.le h_v1v2).mpr intervalIntegrable_const
    have hi4 : IntervalIntegrable g volume v₂ 1 :=
      (intervalIntegrable_congr_Ioo hv21.le h_v21).mpr (hc21.mono (by rw [uIcc_of_le hv21.le])).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4
    have hsp' := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hsp'' := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hLHS : (M.n : ℝ) * ∫ v in M.a..1, g v =
        ((M.n : ℝ) * ∫ v in ρ..v₁, v * askingBarX M ρ e * M.f v) +
        ((M.n : ℝ) * ∫ v in v₂..1, v * M.A v ^ (M.n - 1) * (1 / (M.m : ℝ)) * M.f v) := by
      rw [← hsp, ← hsp', ← hsp'', intervalIntegral_congr_Ioo hρa h_aρ,
        intervalIntegral_congr_Ioo hρv1.le h_ρv1, intervalIntegral_congr_Ioo hv1v2.le h_v1v2,
        intervalIntegral_congr_Ioo hv21.le h_v21, intervalIntegral.integral_zero, intervalIntegral.integral_zero]
      ring
    have hcheb := asking_chebyshev_strict M hρa hρ1 he0 heq
    have hF0_c : ContinuousOn F₀ (Icc ρ v₁) :=
      continuousOn_const.sub (continuousOn_const.sub (M.F_continuousOn.mono (Icc_subset_Icc hρa (le_trans hv1v2.le hv21.le))))
    have hibp01 := welfare_SPA_piece_ibp M hρa hρv1.le (le_trans hv1v2.le hv21.le)
      (c := 1) hF0_c (fun v hv => by
        have hv_open : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt hρa hv.1, lt_trans hv.2 (lt_trans hv1v2 hv21)⟩
        have h := ((M.hF_deriv_open v hv_open).const_sub (M.F v₁)).const_sub (1 - q₁)
        simpa [F₀] using h)
    have hibp21 := welfare_SPA_piece_ibp M (le_trans hρa hρv2.le) hv21.le le_rfl
      (c := 1 / (M.m : ℝ)) (M.A_continuousOn.mono (Icc_subset_Icc (le_trans hρa hρv2.le) le_rfl))
      (fun v hv => by
        have h := M.A_deriv_open ⟨lt_of_le_of_lt (le_trans hρa hρv2.le) hv.1, hv.2⟩
        convert h using 1; ring)
    have hF0_cont_all : ContinuousOn (fun v => effDist M θ (seller0 M) v ^ M.n) (Icc ρ 1) :=
      ((effDist_continuousOn θ (seller0 M)).mono Icc_subset_Iic_self).pow M.n
    have hpot_split : ∫ v in ρ..1, (1 - effDist M θ (seller0 M) v ^ M.n) =
        (1 - ρ) - ((∫ v in ρ..v₁, F₀ v ^ M.n) + (v₂ - v₁) * (1 - q₁) ^ M.n + ∫ v in v₂..1, M.A v ^ M.n) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hF0_cont_all.mono (by rw [uIcc_of_le hρ1.le])).intervalIntegrable),
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      congr 1
      have hp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hF0_cont_all.mono (by rw [uIcc_of_le hρv1.le]; exact Icc_subset_Icc le_rfl (le_trans hv1v2.le hv21.le))).intervalIntegrable)
        ((hF0_cont_all.mono (by rw [uIcc_of_le hv1v2.le]; exact Icc_subset_Icc hρv1.le hv21.le)).intervalIntegrable)
      have hp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hF0_cont_all.mono (by rw [uIcc_of_le hρv2.le]; exact Icc_subset_Icc le_rfl hv21.le)).intervalIntegrable)
        ((hF0_cont_all.mono (by rw [uIcc_of_le hv21.le]; exact Icc_subset_Icc hρv2.le le_rfl)).intervalIntegrable)
      have hc1 : ∫ v in ρ..v₁, effDist M θ (seller0 M) v ^ M.n = ∫ v in ρ..v₁, F₀ v ^ M.n :=
        intervalIntegral_congr_Ioo hρv1.le (fun v hv => by
          rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq hv.1.le (le_trans hv.2.le (le_trans hv1v2.le hv21.le))]
          simp only [show v ≤ askingV1 M ρ e from hv.2.le, ↓reduceIte]; rfl)
      have hc2 : ∫ v in v₁..v₂, effDist M θ (seller0 M) v ^ M.n = (v₂ - v₁) * (1 - q₁) ^ M.n := by
        rw [intervalIntegral_congr_Ioo hv1v2.le (g := fun _ => (1 - q₁) ^ M.n) (fun v hv => by
          rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq (le_trans hρv1.le hv.1.le) (le_trans hv.2.le hv21.le)]
          simp only [show ¬v ≤ askingV1 M ρ e from not_le.mpr hv.1,
            show v ≤ askingV2 M ρ e from hv.2.le, ↓reduceIte]; rfl),
          intervalIntegral.integral_const, smul_eq_mul]
      have hc3 : ∫ v in v₂..1, effDist M θ (seller0 M) v ^ M.n = ∫ v in v₂..1, M.A v ^ M.n :=
        intervalIntegral_congr_Ioo hv21.le (fun v hv => by
          rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq (le_trans hρv2.le hv.1.le) hv.2.le]
          simp only [show ¬v ≤ askingV1 M ρ e from not_le.mpr (lt_trans hv1v2 hv.1),
            show ¬v ≤ askingV2 M ρ e from not_le.mpr hv.1, ↓reduceIte])
      linarith
    have hF0_ρ : F₀ ρ = 1 - t₀ := by dsimp [F₀, t₀]; rw [hFv1]; unfold askingT0; ring
    have hF0_v1 : F₀ v₁ = 1 - q₁ := by dsimp [F₀]; ring
    have hmul_cheb : (M.n : ℝ) * ∫ v in ρ..v₁, v * askingBarX M ρ e * M.f v <
        (M.n : ℝ) * ∫ v in ρ..v₁, v * F₀ v ^ (M.n - 1) * 1 * M.f v := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hcheb hn
    change (M.n : ℝ) * ∫ v in M.a..1, g v < _
    rw [hLHS, hpot_split, hF0_ρ_eff]
    rw [hibp01, hF0_ρ, hF0_v1] at hmul_cheb
    rw [hibp21, hAv2, show M.A 1 = 1 by unfold Market.A; rw [M.hF_1]; ring, one_pow, one_mul]
    linarith
  have hW_dev_lt : totalWelfare M prof θ <
      ρ * (∑ j : Fin M.m, (1 - effDist M θ j ρ ^ M.n)) + potential M (fun _ => ρ) θ := by
    unfold totalWelfare potential
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro j _
      by_cases hj0 : j = seller0 M
      · subst hj0; exact hW_dev_0.le
      · exact (hW_dev_riv j hj0).le
    · exact ⟨seller0 M, Finset.mem_univ _, hW_dev_0⟩
  have hpot_le : potential M (fun _ => ρ) θ ≤ potential M (fun _ => ρ) (unifVisit M) :=
    (vs_sr_iff_maximizes_potential_direct M (fun _ => ρ) (fun _ => hρ0.le) (fun _ => hρ1.le)
      (unifVisit M)).mp (isSR_SPA_unif M hρ0.le hρ1.le hρa) θ
  have hsales_lt : ∑ j : Fin M.m, (1 - effDist M θ j ρ ^ M.n) <
      ∑ j : Fin M.m, (1 - effDist M (unifVisit M) j ρ ^ M.n) := by
    have hsum_dev : ∑ j : Fin M.m, (1 - effDist M θ j ρ ^ M.n) =
        (1 - (1 - t₀) ^ M.n) + ((M.m : ℝ) - 1) * (1 - (1 - q₀) ^ M.n) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (seller0 M))]
      have h0 : effDist M θ (seller0 M) ρ = 1 - t₀ := by
        rw [effDist_askingVisit_seller0 M hρa hρ1 he0 heq le_rfl hρ1.le]
        simp only [show ρ ≤ askingV1 M ρ e from hρv1.le, ↓reduceIte]; rw [hFv1]; dsimp [t₀]; unfold askingT0; ring
      have hr : ∀ j ∈ Finset.univ.erase (seller0 M),
          1 - effDist M θ j ρ ^ M.n = 1 - (1 - q₀) ^ M.n := by
        intro j hj
        rw [effDist_askingVisit_rival M hρa hρ1 he0 heq (Finset.ne_of_mem_erase hj) le_rfl hρ1.le]
        simp only [show ρ ≤ askingV1 M ρ e from hρv1.le, ↓reduceIte]; rfl
      rw [h0, Finset.sum_congr rfl hr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (by have := M.hm; omega), Nat.cast_one]
    have hsum_eq : ∑ j : Fin M.m, (1 - effDist M (unifVisit M) j ρ ^ M.n) =
        (M.m : ℝ) * (1 - (1 - qRho M ρ) ^ M.n) := by
      have h : ∀ j : Fin M.m, 1 - effDist M (unifVisit M) j ρ ^ M.n = 1 - (1 - qRho M ρ) ^ M.n := by
        intro j; rw [effDist_unif M j ⟨hρa, hρ1.le⟩]; unfold Market.A qRho; ring
      simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_dev, hsum_eq]
    have hmass : t₀ + ((M.m : ℝ) - 1) * q₀ = (M.m : ℝ) * qRho M ρ := by
      dsimp [t₀, q₀]; unfold askingT0 askingQ1 askingQ0
      field_simp [hm1.ne']; ring
    exact theorem4_asking_price_lowers_sales M.hm M.hn (lt_trans hq0_lt_qr hqr_lt_t0) ht0_lt1.le hmass
  rw [hW_eq_tot]
  have hmul_lt := mul_lt_mul_of_pos_left hsales_lt hρ0
  linarith

/-- **Distributional and Welfare Effects of Asking Prices (Main Paper Sec. 5.1 & Lemma R2.1)**:
Under the asking-price deviation `(ρ, {(ρ, β(e))})` against `SPA(ρ)^{m-1}` (`ρ ∈ (0, 1)`, `M.a ≤ ρ`):
- **(i) Low types strictly gain:** `s_dev(ρ) = s_eq(ρ) = 0` and for `v_m ∈ (ρ, v₁)` with
  `A(v_m) = 1 - q₀`, `s_eq(v) < s_dev(v)` for all `v ∈ (ρ, v_m]`.
- **(ii) High types strictly lose `Θ(e²)`:** for all `v ∈ [v₂, 1]`,
  `s_eq(v) - s_dev(v) = s_eq(v₂) - s_dev(v₂) = (n - 1)(1 - q_ρ)^(n - 2) * ((m - 1)/(8 m f(ρ))) * e² + o(e²)`
  (strictly `> 0` for small `e`).
- **(iii) Aggregate buyer surplus strictly falls:**
  `BS_dev - BS_eq = -n(n - 1)(1 - q_ρ)^(n - 2) * ((m - 1)(1 - F(ρ))/(8 m f(ρ))) * e² + o(e²)`,
  strictly negative for all sufficiently small `e > 0` (and small `β - ρ > 0`).
- **(iv) Global welfare drop:** for EVERY `e ∈ (0, q_ρ)` (hence every `β > ρ` inducing this
  asking-price continuation), `W_dev < W_eq` strictly! -/
theorem asking_price_welfare_and_surplus (M : Market) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρa : M.a ≤ ρ) :
    let profEq : Fin M.m → HierarchicalMech := fun _ => SPA ρ hρ0.le hρ1.le
    let s_eq : ℝ → ℝ := fun v =>
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (unifVisit M) (seller0 M)) v
    let s_dev : ℝ → ℝ → ℝ := fun e v =>
      surplus M (SPA ρ hρ0.le hρ1.le) (effDist M (askingVisit M ρ e) (rivalIdx M)) v
    let BS_eq : ℝ := aggBuyerSurplus M profEq (unifVisit M)
    let W_eq : ℝ := totalWelfare M profEq (unifVisit M)
    -- (i) Low types strictly gain on `(ρ, v_m]` for every `e ∈ (0, q_ρ)`
    (∀ e ∈ Ioo (0 : ℝ) (qRho M ρ),
      s_dev e ρ = 0 ∧ s_eq ρ = 0 ∧
      ρ < askingVm M ρ e ∧ askingVm M ρ e < askingV1 M ρ e ∧
      M.A (askingVm M ρ e) = 1 - askingQ0 M ρ e ∧
      ∀ v ∈ Ioc ρ (askingVm M ρ e), s_eq v < s_dev e v) ∧
    -- (ii) High types `[v₂, 1]` suffer constant surplus drop `Θ(e²)`
    ((∀ e ∈ Ioo (0 : ℝ) (qRho M ρ), ∀ v ∈ Icc (askingV2 M ρ e) 1,
        s_eq v - s_dev e v = s_eq (askingV2 M ρ e) - s_dev e (askingV2 M ρ e)) ∧
      Tendsto (fun e => (s_eq (askingV2 M ρ e) - s_dev e (askingV2 M ρ e)) / e ^ 2)
        (𝓝[>] 0)
        (nhds (((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
          (((M.m : ℝ) - 1) / (8 * (M.m : ℝ) * M.f ρ)))) ∧
      ∀ᶠ e in 𝓝[>] 0, ∀ v ∈ Icc (askingV2 M ρ e) 1, 0 < s_eq v - s_dev e v) ∧
    -- (iii) Aggregate buyer surplus strictly falls by `Θ(e²)` (for small `e` and small `β - ρ`)
    (Tendsto (fun e =>
        (if h : 0 < e ∧ e < qRho M ρ then
          have hc := asking_coords M hρa hρ1 h.1 h.2
          aggBuyerSurplus M (askingProfile M ρ (askingBeta M ρ e) hρ0.le
            (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le))
            (askingVisit M ρ e) - BS_eq
        else 0) / e ^ 2)
        (𝓝[>] 0)
        (nhds (-((M.n : ℝ) * ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
          (((M.m : ℝ) - 1) * (1 - M.F ρ) / (8 * (M.m : ℝ) * M.f ρ))))) ∧
      ∃ β₀ ∈ Ioo ρ 1, ∃ eOfβ : ℝ → ℝ, ∀ᶠ β in 𝓝[>] ρ,
        ∃ (_he : eOfβ β ∈ Ioo (0 : ℝ) (qRho M ρ)) (hρβ : ρ < β) (hβ1 : β ≤ 1),
          askingBeta M ρ (eOfβ β) = β ∧
          IsSR M (askingProfile M ρ β hρ0.le hρβ hβ1) (askingVisit M ρ (eOfβ β)) ∧
          aggBuyerSurplus M (askingProfile M ρ β hρ0.le hρβ hβ1) (askingVisit M ρ (eOfβ β)) < BS_eq) ∧
    -- (iv) Global strict welfare drop for EVERY `e ∈ (0, q_ρ)`
    (∀ (e : ℝ) (_he0 : 0 < e) (_heq : e < qRho M ρ)
      (hρβ : ρ < askingBeta M ρ e) (hβ1 : askingBeta M ρ e ≤ 1),
      IsSR M (askingProfile M ρ (askingBeta M ρ e) hρ0.le hρβ hβ1) (askingVisit M ρ e) ∧
      totalWelfare M (askingProfile M ρ (askingBeta M ρ e) hρ0.le hρβ hβ1) (askingVisit M ρ e) < W_eq) := by
  intro profEq s_eq s_dev BS_eq W_eq
  have hqpos := qRho_pos M hρa hρ1
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn := M.n_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hfρ : 0 < M.f ρ := M.hf_pos ρ ⟨hρa, hρ1.le⟩
  have hhigh_lim := asking_high_surplus_drop_tendsto M hρ0 hρ1 hρa
  have hBS_lim := asking_BS_tendsto M hρ0 hρ1 hρa
  have hconst_high : ∀ e ∈ Ioo (0 : ℝ) (qRho M ρ), ∀ v ∈ Icc (askingV2 M ρ e) 1,
      s_eq v - s_dev e v = s_eq (askingV2 M ρ e) - s_dev e (askingV2 M ρ e) := by
    intro e he v hv
    have hc := asking_coords M hρa hρ1 he.1 he.2
    have hρv2 : ρ < askingV2 M ρ e := lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
    have hv1v2 : askingV1 M ρ e < askingV2 M ρ e := hc.2.2.2.2.2.2.1
    have hv21 : askingV2 M ρ e < 1 := hc.2.2.2.2.2.2.2.1
    have hA_c : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc ρ 1) :=
      (M.A_continuousOn.mono (Icc_subset_Icc hρa le_rfl)).pow _
    have hspA : ∫ u in ρ..v, M.A u ^ (M.n - 1) =
        (∫ u in ρ..askingV2 M ρ e, M.A u ^ (M.n - 1)) + ∫ u in askingV2 M ρ e..v, M.A u ^ (M.n - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hA_c.mono (by rw [uIcc_of_le hρv2.le]; exact Icc_subset_Icc le_rfl hv21.le)).intervalIntegrable)
        ((hA_c.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc hρv2.le hv.2)).intervalIntegrable)).symm
    dsimp [s_eq, s_dev]
    rw [surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M) (le_trans hρ0.le (le_trans hρv2.le hv.1)) hv.2,
      surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M) (le_trans hρ0.le hρv2.le) hv21.le,
      surplus_askingVisit_rival M hρ0 hρ1 hρa he.1 he.2 (rivalIdx_ne_seller0 M)
        (le_trans hρ0.le (le_trans hρv2.le hv.1)) hv.2,
      surplus_askingVisit_rival M hρ0 hρ1 hρa he.1 he.2 (rivalIdx_ne_seller0 M)
        (le_trans hρ0.le hρv2.le) hv21.le]
    have h1 : ¬askingV2 M ρ e ≤ ρ := not_le.mpr hρv2
    have h2 : ¬askingV2 M ρ e ≤ askingV1 M ρ e := not_le.mpr hv1v2
    have h3 : ¬v ≤ ρ := not_le.mpr (lt_of_lt_of_le hρv2 hv.1)
    have h4 : ¬v ≤ askingV1 M ρ e := not_le.mpr (lt_of_lt_of_le hv1v2 hv.1)
    rcases eq_or_lt_of_le hv.1 with rfl | hgt
    · simp [h1, h2]
    · have h5 : ¬v ≤ askingV2 M ρ e := not_le.mpr hgt
      simp only [h1, h2, h3, h4, h5, le_rfl, ↓reduceIte]
      rw [hspA]; ring
  refine ⟨?_, ⟨hconst_high, hhigh_lim, ?_⟩, ⟨hBS_lim, ?_⟩, ?_⟩
  · -- Part (i): Low types strictly gain
    intro e he
    have hc := asking_coords M hρa hρ1 he.1 he.2
    have hvm := askingVm_spec M hρa hρ1 he.1 he.2
    have hsdev_ρ : s_dev e ρ = 0 := by
      dsimp [s_dev]
      rw [surplus_askingVisit_rival M hρ0 hρ1 hρa he.1 he.2 (rivalIdx_ne_seller0 M) hρ0.le hρ1.le]
      simp
    have hseq_ρ : s_eq ρ = 0 := by
      dsimp [s_eq]
      rw [surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M) hρ0.le hρ1.le]; simp
    refine ⟨hsdev_ρ, hseq_ρ, hvm.1, hvm.2.1, hvm.2.2, fun v hv => ?_⟩
    have hv1 : v ≤ 1 := le_trans hv.2 (le_trans hvm.2.1.le (le_trans hc.2.2.2.2.2.2.1.le hc.2.2.2.2.2.2.2.1.le))
    dsimp [s_eq, s_dev]
    rw [surplus_SPA_unif M hρ0.le hρ1.le hρa (seller0 M) (le_trans hρ0.le hv.1.le) hv1,
      surplus_askingVisit_rival M hρ0 hρ1 hρa he.1 he.2 (rivalIdx_ne_seller0 M) (le_trans hρ0.le hv.1.le) hv1]
    have h1 : ¬v ≤ ρ := not_le.mpr hv.1
    have h2 : v ≤ askingV1 M ρ e := le_trans hv.2 hvm.2.1.le
    simp only [h1, h2, ↓reduceIte]
    have hconst : (v - ρ) * askingBarX M ρ e = ∫ _ in ρ..v, (1 - askingQ0 M ρ e) ^ (M.n - 1) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; rfl
    rw [hconst, ← sub_pos]
    have hA_cont : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc ρ v) :=
      (M.A_continuousOn.mono (Icc_subset_Icc hρa hv1)).pow _
    rw [← intervalIntegral.integral_sub intervalIntegrable_const
      ((hA_cont.mono (by rw [uIcc_of_le hv.1.le])).intervalIntegrable)]
    apply intervalIntegral.integral_pos hv.1 (continuousOn_const.sub hA_cont)
    · intro u hu
      have hu_mem : u ∈ Icc M.a 1 := ⟨le_trans hρa hu.1.le, le_trans hu.2 hv1⟩
      have hvm_mem : askingVm M ρ e ∈ Icc M.a 1 :=
        ⟨le_trans hρa hvm.1.le, le_trans hvm.2.1.le (le_trans hc.2.2.2.2.2.2.1.le hc.2.2.2.2.2.2.2.1.le)⟩
      have hAle : M.A u ≤ 1 - askingQ0 M ρ e := by
        rw [← hvm.2.2]; unfold Market.A
        have hF := M.F_strictMonoOn.monotoneOn hu_mem hvm_mem (le_trans hu.2 hv.2)
        have := div_le_div_of_nonneg_right (by linarith : 1 - M.F (askingVm M ρ e) ≤ 1 - M.F u) hm.le
        linarith
      exact sub_nonneg.mpr (pow_le_pow_left₀ (M.br_A_pos hu_mem).le hAle _)
    · let u0 := (ρ + v) / 2
      have hu0_gt : ρ < u0 := by dsimp [u0]; linarith [hv.1]
      have hu0_lt : u0 < v := by dsimp [u0]; linarith [hv.1]
      have hu0_mem : u0 ∈ Icc M.a 1 := ⟨le_trans hρa hu0_gt.le, le_trans hu0_lt.le hv1⟩
      have hvm_mem : askingVm M ρ e ∈ Icc M.a 1 :=
        ⟨le_trans hρa hvm.1.le, le_trans hvm.2.1.le (le_trans hc.2.2.2.2.2.2.1.le hc.2.2.2.2.2.2.2.1.le)⟩
      refine ⟨u0, ⟨hu0_gt.le, hu0_lt.le⟩, sub_pos.mpr ?_⟩
      have hAlt : M.A u0 < 1 - askingQ0 M ρ e := by
        rw [← hvm.2.2]; unfold Market.A
        have hF := M.F_strictMonoOn hu0_mem hvm_mem (lt_of_lt_of_le hu0_lt hv.2)
        have := div_lt_div_of_pos_right (by linarith : 1 - M.F (askingVm M ρ e) < 1 - M.F u0) hm
        linarith
      exact pow_lt_pow_left₀ hAlt (M.br_A_pos hu0_mem).le M.n_sub_one_ne_zero
  · -- Part (ii) eventual positivity on `[v₂, 1]`
    have hLpos : 0 < ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
        (((M.m : ℝ) - 1) / (8 * (M.m : ℝ) * M.f ρ)) := by
      have hApos : 0 < 1 - qRho M ρ := by
        have := M.br_A_pos ⟨hρa, hρ1.le⟩; unfold Market.A qRho at *; linarith
      positivity
    filter_upwards [Ioo_mem_nhdsGT hqpos, hhigh_lim.eventually (Ioi_mem_nhds hLpos)] with e he hpos v hv
    rw [hconst_high e he v hv]
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos he.1)).mp hpos
  · -- Part (iii) `β`-parameterized eventual strict BS drop
    obtain ⟨β₀, hβ₀, eOfβ, hspec, _, ho_eOfβ, _, _⟩ := theorem3_asking_price_gain M hρ0 hρ1 hρa
    have hLBS_neg : -((M.n : ℝ) * ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
        (((M.m : ℝ) - 1) * (1 - M.F ρ) / (8 * (M.m : ℝ) * M.f ρ))) < 0 := by
      have hApos : 0 < 1 - qRho M ρ := by
        have := M.br_A_pos ⟨hρa, hρ1.le⟩; unfold Market.A qRho at *; linarith
      have h1F : 0 < 1 - M.F ρ := by
        have hlt : M.F ρ < 1 := by
          rw [← M.hF_1]; exact M.F_strictMonoOn ⟨hρa, hρ1.le⟩ (right_mem_Icc.mpr M.ha1.le) hρ1
        linarith
      have hpos : 0 < (M.n : ℝ) * ((M.n : ℝ) - 1) * (1 - qRho M ρ) ^ (M.n - 2) *
          (((M.m : ℝ) - 1) * (1 - M.F ρ) / (8 * (M.m : ℝ) * M.f ρ)) := by positivity
      linarith
    have hBS_neg_e : ∀ᶠ e in 𝓝[>] 0,
        ∀ (he0 : 0 < e) (heq : e < qRho M ρ) (hρβ : ρ < askingBeta M ρ e) (hβ1 : askingBeta M ρ e ≤ 1),
          aggBuyerSurplus M (askingProfile M ρ (askingBeta M ρ e) hρ0.le hρβ hβ1) (askingVisit M ρ e) < BS_eq := by
      filter_upwards [hBS_lim.eventually (Iio_mem_nhds hLBS_neg)] with e hlt he0 heq hρβ hβ1
      simp only [he0, heq, and_self, ↓reduceDIte] at hlt
      have hdiff := (div_neg_iff.mp hlt).resolve_left (fun h => by linarith [sq_pos_of_pos he0, h.2])
      exact sub_neg.mp hdiff.1
    have heOfβ_lim0 : Tendsto eOfβ (𝓝[>] ρ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hF_cont : ContinuousWithinAt M.F (Icc M.a 1) ρ := M.F_continuousOn ρ ⟨hρa, hρ1.le⟩
        have hβ_in : Tendsto id (𝓝[>] ρ) (𝓝[Icc M.a 1] ρ) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
          filter_upwards [Ioo_mem_nhdsGT hρ1] with β hβ
          exact ⟨le_trans hρa hβ.1.le, hβ.2.le⟩
        have hF_lim : Tendsto (fun β => 4 / ((M.m : ℝ) + 3) * (M.F β - M.F ρ)) (𝓝[>] ρ) (nhds 0) := by
          have h1 := ((hF_cont.tendsto.comp hβ_in).sub (tendsto_const_nhds (x := M.F ρ))).const_mul (4 / ((M.m : ℝ) + 3))
          simpa [sub_self] using h1
        have hsub0 : Tendsto (fun β => β - ρ) (𝓝[>] ρ) (nhds 0) := by
          have hid : Tendsto (fun β : ℝ => β) (𝓝[>] ρ) (nhds ρ) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa [sub_self] using hid.sub (tendsto_const_nhds (x := ρ))
        have hrem : Tendsto (fun β => eOfβ β - 4 / ((M.m : ℝ) + 3) * (M.F β - M.F ρ)) (𝓝[>] ρ) (nhds 0) := by
          have h := (ho_eOfβ.tendsto_div_nhds_zero).mul hsub0
          rw [zero_mul] at h
          refine h.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with β hβ
          exact div_mul_cancel₀ _ (sub_pos.mpr (mem_Ioi.mp hβ)).ne'
        simpa using hrem.add hF_lim
      · filter_upwards [Ioo_mem_nhdsGT hβ₀.1] with β hβ
        exact (hspec β hβ).1.1
    refine ⟨β₀, hβ₀, eOfβ, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hβ₀.1, heOfβ_lim0.eventually hBS_neg_e] with β hβ hneg
    have hsp := hspec β hβ
    have hβ1 : β ≤ 1 := le_trans hβ.2.le hβ₀.2.le
    refine ⟨hsp.1, hβ.1, hβ1, hsp.2.1, hsp.2.2 hβ1, ?_⟩
    have h1 := hneg hsp.1.1 hsp.1.2 (by rw [hsp.2.1]; exact hβ.1) (by rw [hsp.2.1]; exact hβ1)
    have hprof_eq := askingProfile_eq_of_eq M hsp.2.1 hρ0.le
      (by rw [hsp.2.1]; exact hβ.1) (by rw [hsp.2.1]; exact hβ1) hβ.1 hβ1
    rwa [hprof_eq] at h1
  · -- Part (iv): Global strict welfare drop for EVERY `e ∈ (0, q_ρ)`
    intro e he0 heq hρβ hβ1
    exact ⟨theorem3_asking_price_sr M hρ0 hρ1 hρa he0 heq hρβ hβ1,
      asking_welfare_drop M hρ0 hρ1 hρa he0 heq hρβ hβ1⟩

end Section2

/-! ## Section 3: Virág (2007) No-Withholding Failure (`a = 0`) and Covered Contrast (`a > 0`)

We formalize Proposition `prop:nowithhold` from `paper/supplementary-referee-defense.tex`:
1. When `M.a = 0`, against `SPA(0)^{m-1}`, for every sufficiently small `y = 1/m - q₁ > 0`,
   the unique asking-price deviation `(0, {(0, β(y))})` with `IsSR` continuation `θ` raises
   seller 0's revenue by `(n(n-1)(m-1) / (2(m+1)² f(0))) * ((m-1)/m)^(n-2) * y² + o(y²) > 0`.
2. In the `U[0, 1]`, `m = n = 2` benchmark, exact closed-form `R₁ = 1/12 + (y² / 9) * (1 - 8 * y) > 1/12`
   for every `y ∈ (0, 1/8)`.
3. In sharp contrast, when `0 < M.a`, `M.psi` is nondecreasing, and `0 ≤ M.psi M.a`, EVERY
   no-withholding deviation `(0, P)` and EVERY `IsSR` continuation against `SPA(0)^{m-1}`
   satisfies `sellerRev_dev ≤ sellerRev_sym`. -/

section Section3

/-- Seller-0 interim surplus under `(0, {(0, β(e))})` when `M.a = 0`. -/
private lemma surplus_askingVisit_seller0_zero (M : Market) (ha0 : M.a = 0)
    {e : ℝ} (he0 : 0 < e) (heq : e < qRho M 0)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h0β : 0 < askingBeta M 0 e) (hβ1 : askingBeta M 0 e ≤ 1) :
    surplus M (askingMech 0 (askingBeta M 0 e) le_rfl h0β hβ1)
      (effDist M (askingVisit M 0 e) (seller0 M)) v =
      if v ≤ askingBeta M 0 e then v * askingBarX M 0 e
      else if v ≤ askingV2 M 0 e then
        askingBeta M 0 e * askingBarX M 0 e +
          (v - askingBeta M 0 e) * (1 - askingQ1 M 0 e) ^ (M.n - 1)
      else
        askingBeta M 0 e * askingBarX M 0 e +
          (askingV2 M 0 e - askingBeta M 0 e) * (1 - askingQ1 M 0 e) ^ (M.n - 1) +
          ∫ u in askingV2 M 0 e..v, M.A u ^ (M.n - 1) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hc := asking_coords M h0a zero_lt_one he0 heq
  rcases hc with ⟨_, _, _, _, _, h0v1, hv1v2, hv21, hFv1, _, _, _, _, hbarx, hv1β, hβv2⟩
  set β := askingBeta M 0 e
  set v₁ := askingV1 M 0 e
  set v₂ := askingV2 M 0 e
  set q₁ := askingQ1 M 0 e
  set t₀ := askingT0 M 0 e
  set barx := askingBarX M 0 e
  set mech := askingMech 0 β le_rfl h0β hβ1
  set F0 := effDist M (askingVisit M 0 e) (seller0 M)
  have hF0_0 : F0 0 = 1 - t₀ := by
    dsimp [F0]
    rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq le_rfl zero_le_one]
    simp only [show (0 : ℝ) ≤ askingV1 M 0 e from h0v1.le, ↓reduceIte]
    change 1 - askingQ1 M 0 e - (M.F v₁ - M.F 0) = 1 - t₀
    rw [hFv1]; dsimp [t₀]; unfold askingT0; ring
  have hF0_β : F0 β = 1 - q₁ := by
    dsimp [F0]
    rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq h0β.le hβ1]
    simp only [show ¬β ≤ askingV1 M 0 e from not_le.mpr hv1β,
      show β ≤ askingV2 M 0 e from hβv2.le, ↓reduceIte]; rfl
  have ha_1 : ∀ u ∈ Ioo (0 : ℝ) β, alloc M mech F0 u = barx := by
    intro u hu; unfold alloc mech askingMech; dsimp
    simp only [not_lt.mpr hu.1.le, hu.1, hu.2, and_self, decide_true, List.find?_cons_of_pos, ↓reduceIte]
    rw [hF0_0, hF0_β]; exact hbarx.symm
  have ha_2 : ∀ u ∈ Ioo β v₂, alloc M mech F0 u = (1 - q₁) ^ (M.n - 1) := by
    intro u hu; unfold alloc mech askingMech; dsimp
    have hnot : ¬(0 < u ∧ u < β) := fun h => not_lt.mpr hu.1.le h.2
    simp only [not_lt.mpr (le_trans h0β.le hu.1.le), hnot, decide_false, List.find?_cons_of_neg,
      List.find?_nil, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    dsimp [F0]
    rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq (le_trans h0β.le hu.1.le) (le_trans hu.2.le hv21.le)]
    simp only [show ¬u ≤ askingV1 M 0 e from not_le.mpr (lt_trans hv1β hu.1),
      show u ≤ askingV2 M 0 e from hu.2.le, ↓reduceIte]; rfl
  have ha_3 : ∀ u ∈ Ioo v₂ 1, alloc M mech F0 u = M.A u ^ (M.n - 1) := by
    intro u hu; unfold alloc mech askingMech; dsimp
    have hnot : ¬(0 < u ∧ u < β) := fun h => not_lt.mpr (le_trans hβv2.le hu.1.le) h.2
    simp only [not_lt.mpr (le_trans h0β.le (le_trans hβv2.le hu.1.le)), hnot, decide_false,
      List.find?_cons_of_neg, List.find?_nil, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
    dsimp [F0]
    rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq (le_trans h0β.le (le_trans hβv2.le hu.1.le)) hu.2.le]
    simp only [show ¬u ≤ askingV1 M 0 e from not_le.mpr (lt_trans hv1v2 hu.1),
      show ¬u ≤ askingV2 M 0 e from not_le.mpr hu.1, ↓reduceIte]
  have hi1 : ∀ x, 0 ≤ x → x ≤ β →
      IntervalIntegrable (alloc M mech F0) volume 0 x ∧ ∫ u in (0 : ℝ)..x, alloc M mech F0 u = x * barx := by
    intro x hx0 hxβ
    have hc' : ∀ u ∈ Ioo (0 : ℝ) x, alloc M mech F0 u = barx := fun u hu => ha_1 u ⟨hu.1, lt_of_lt_of_le hu.2 hxβ⟩
    refine ⟨(intervalIntegrable_congr_Ioo hx0 hc').mpr intervalIntegrable_const, ?_⟩
    rw [intervalIntegral_congr_Ioo hx0 hc', intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hi2 : ∀ x, β ≤ x → x ≤ v₂ →
      IntervalIntegrable (alloc M mech F0) volume β x ∧
      ∫ u in β..x, alloc M mech F0 u = (x - β) * (1 - q₁) ^ (M.n - 1) := by
    intro x h1 h2
    have hc' : ∀ u ∈ Ioo β x, alloc M mech F0 u = (1 - q₁) ^ (M.n - 1) :=
      fun u hu => ha_2 u ⟨hu.1, lt_of_lt_of_le hu.2 h2⟩
    refine ⟨(intervalIntegrable_congr_Ioo h1 hc').mpr intervalIntegrable_const, ?_⟩
    rw [intervalIntegral_congr_Ioo h1 hc', intervalIntegral.integral_const, smul_eq_mul]
  unfold surplus
  split_ifs with hvβ hvv2
  · exact (hi1 v hv0 hvβ).2
  · push Not at hvβ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1 β h0β.le le_rfl).1 (hi2 v hvβ.le hvv2).1,
      (hi1 β h0β.le le_rfl).2, (hi2 v hvβ.le hvv2).2]
  · push Not at hvβ hvv2
    have hc3 : ∀ u ∈ Ioo v₂ v, alloc M mech F0 u = M.A u ^ (M.n - 1) :=
      fun u hu => ha_3 u ⟨hu.1, lt_of_lt_of_le hu.2 hv1⟩
    have hcontA : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc v₂ v) :=
      (M.A_continuousOn.mono (Icc_subset_Icc (le_trans h0a (by linarith)) hv1)).pow _
    have hi3 : IntervalIntegrable (alloc M mech F0) volume v₂ v :=
      (intervalIntegrable_congr_Ioo hvv2.le hc3).mpr (hcontA.mono (by rw [uIcc_of_le hvv2.le])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hi1 β h0β.le le_rfl).1.trans (hi2 v₂ hβv2.le le_rfl).1) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1 β h0β.le le_rfl).1 (hi2 v₂ hβv2.le le_rfl).1,
      (hi1 β h0β.le le_rfl).2, (hi2 v₂ hβv2.le le_rfl).2, intervalIntegral_congr_Ioo hvv2.le hc3]

/-- Rival interim surplus under `SPA(0)` facing `(0, {(0, β(e))})` when `M.a = 0`. -/
private lemma surplus_askingVisit_rival_zero (M : Market) (ha0 : M.a = 0)
    {e : ℝ} (he0 : 0 < e) (heq : e < qRho M 0)
    {j : Fin M.m} (hj : j ≠ seller0 M) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    surplus M (SPA 0 le_rfl zero_le_one) (effDist M (askingVisit M 0 e) j) v =
      if v ≤ askingV1 M 0 e then v * askingBarX M 0 e
      else if v ≤ askingV2 M 0 e then
        askingV1 M 0 e * askingBarX M 0 e +
          ∫ u in askingV1 M 0 e..v, askingFriv M 0 e u ^ (M.n - 1)
      else
        askingV1 M 0 e * askingBarX M 0 e +
          (∫ u in askingV1 M 0 e..askingV2 M 0 e, askingFriv M 0 e u ^ (M.n - 1)) +
          ∫ u in askingV2 M 0 e..v, M.A u ^ (M.n - 1) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hc := asking_coords M h0a zero_lt_one he0 heq
  rcases hc with ⟨_, _, _, _, _, h0v1, hv1v2, hv21, _, _, _, _, _, _, _, _⟩
  set v₁ := askingV1 M 0 e
  set v₂ := askingV2 M 0 e
  set barx := askingBarX M 0 e
  set mech := SPA 0 le_rfl zero_le_one
  set Fj := effDist M (askingVisit M 0 e) j
  have ha_1 : ∀ u ∈ Ioo (0 : ℝ) v₁, alloc M mech Fj u = barx := by
    intro u hu; unfold alloc mech SPA; dsimp
    simp only [not_lt.mpr hu.1.le, ↓reduceIte]
    dsimp [Fj]
    rw [effDist_askingVisit_rival M h0a zero_lt_one he0 heq hj hu.1.le (le_trans hu.2.le (le_trans hv1v2.le hv21.le))]
    simp only [show u ≤ askingV1 M 0 e from hu.2.le, ↓reduceIte]; rfl
  have ha_2 : ∀ u ∈ Ioo v₁ v₂, alloc M mech Fj u = askingFriv M 0 e u ^ (M.n - 1) := by
    intro u hu; unfold alloc mech SPA; dsimp
    simp only [not_lt.mpr (le_trans h0v1.le hu.1.le), ↓reduceIte]
    dsimp [Fj]
    rw [effDist_askingVisit_rival M h0a zero_lt_one he0 heq hj (le_trans h0v1.le hu.1.le) (le_trans hu.2.le hv21.le)]
    simp only [show ¬u ≤ askingV1 M 0 e from not_le.mpr hu.1,
      show u ≤ askingV2 M 0 e from hu.2.le, ↓reduceIte]
  have ha_3 : ∀ u ∈ Ioo v₂ 1, alloc M mech Fj u = M.A u ^ (M.n - 1) := by
    intro u hu; unfold alloc mech SPA; dsimp
    simp only [not_lt.mpr (le_trans h0v1.le (le_trans hv1v2.le hu.1.le)), ↓reduceIte]
    dsimp [Fj]
    rw [effDist_askingVisit_rival M h0a zero_lt_one he0 heq hj (le_trans h0v1.le (le_trans hv1v2.le hu.1.le)) hu.2.le]
    simp only [show ¬u ≤ askingV1 M 0 e from not_le.mpr (lt_trans hv1v2 hu.1),
      show ¬u ≤ askingV2 M 0 e from not_le.mpr hu.1, ↓reduceIte]
  have hi1 : ∀ x, 0 ≤ x → x ≤ v₁ →
      IntervalIntegrable (alloc M mech Fj) volume 0 x ∧ ∫ u in (0 : ℝ)..x, alloc M mech Fj u = x * barx := by
    intro x h1 h2
    have hc' : ∀ u ∈ Ioo (0 : ℝ) x, alloc M mech Fj u = barx := fun u hu => ha_1 u ⟨hu.1, lt_of_lt_of_le hu.2 h2⟩
    refine ⟨(intervalIntegrable_congr_Ioo h1 hc').mpr intervalIntegrable_const, ?_⟩
    rw [intervalIntegral_congr_Ioo h1 hc', intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hcontFriv : ContinuousOn (fun u => askingFriv M 0 e u ^ (M.n - 1)) (Icc v₁ v₂) := by
    have hF_sub := M.F_continuousOn.mono (Icc_subset_Icc (le_trans h0a h0v1.le) hv21.le)
    unfold askingFriv; fun_prop
  have hi2 : ∀ x, v₁ ≤ x → x ≤ v₂ →
      IntervalIntegrable (alloc M mech Fj) volume v₁ x ∧
      ∫ u in v₁..x, alloc M mech Fj u = ∫ u in v₁..x, askingFriv M 0 e u ^ (M.n - 1) := by
    intro x h1 h2
    have hc' : ∀ u ∈ Ioo v₁ x, alloc M mech Fj u = askingFriv M 0 e u ^ (M.n - 1) :=
      fun u hu => ha_2 u ⟨hu.1, lt_of_lt_of_le hu.2 h2⟩
    refine ⟨(intervalIntegrable_congr_Ioo h1 hc').mpr
      ((hcontFriv.mono (by rw [uIcc_of_le h1]; exact Icc_subset_Icc le_rfl h2)).intervalIntegrable),
      intervalIntegral_congr_Ioo h1 hc'⟩
  unfold surplus
  split_ifs with hvv1 hvv2
  · exact (hi1 v hv0 hvv1).2
  · push Not at hvv1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi1 v₁ h0v1.le le_rfl).1 (hi2 v hvv1.le hvv2).1,
      (hi1 v₁ h0v1.le le_rfl).2, (hi2 v hvv1.le hvv2).2]
  · push Not at hvv1 hvv2
    have hc3 : ∀ u ∈ Ioo v₂ v, alloc M mech Fj u = M.A u ^ (M.n - 1) :=
      fun u hu => ha_3 u ⟨hu.1, lt_of_lt_of_le hu.2 hv1⟩
    have hcontA : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc v₂ v) :=
      (M.A_continuousOn.mono (Icc_subset_Icc (le_trans h0a (by linarith)) hv1)).pow _
    have hi3 : IntervalIntegrable (alloc M mech Fj) volume v₂ v :=
      (intervalIntegrable_congr_Ioo hvv2.le hc3).mpr (hcontA.mono (by rw [uIcc_of_le hvv2.le])).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hi1 v₁ h0v1.le le_rfl).1.trans (hi2 v₂ hv1v2.le le_rfl).1) hi3,
      ← intervalIntegral.integral_add_adjacent_intervals (hi1 v₁ h0v1.le le_rfl).1 (hi2 v₂ hv1v2.le le_rfl).1,
      (hi1 v₁ h0v1.le le_rfl).2, (hi2 v₂ hv1v2.le le_rfl).2, intervalIntegral_congr_Ioo hvv2.le hc3]

/-- Sequential rationality of `(0, {(0, β(e))})` against `SPA(0)^{m-1}` when `M.a = 0`. -/
lemma askingZero_sr (M : Market) (ha0 : M.a = 0)
    {e : ℝ} (he0 : 0 < e) (heq : e < qRho M 0)
    (h0β : 0 < askingBeta M 0 e) (hβ1 : askingBeta M 0 e ≤ 1) :
    IsSR M (askingProfile M 0 (askingBeta M 0 e) le_rfl h0β hβ1) (askingVisit M 0 e) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hc := asking_coords M h0a zero_lt_one he0 heq
  rcases hc with ⟨_, _, hq0_lt_qr, _, _, h0v1, hv1v2, hv21, _, _, _, hFriv1, _, _, hv1β, hβv2⟩
  set β := askingBeta M 0 e
  set v₁ := askingV1 M 0 e
  set v₂ := askingV2 M 0 e
  set q₁ := askingQ1 M 0 e
  set q₀ := askingQ0 M 0 e
  set barx := askingBarX M 0 e
  set prof := askingProfile M 0 β le_rfl h0β hβ1
  set θ := askingVisit M 0 e
  have hbal := askingBeta_balance M h0a zero_lt_one he0 heq
  simp only [sub_zero] at hbal
  have hqhalf := qRho_le_half M h0a zero_le_one
  have hFriv_range : ∀ u ∈ Icc v₁ v₂, barx ≤ askingFriv M 0 e u ^ (M.n - 1) ∧
      askingFriv M 0 e u ^ (M.n - 1) ≤ (1 - q₁) ^ (M.n - 1) := by
    intro u hu
    have hu_mem : u ∈ Icc M.a 1 := ⟨le_trans h0a (le_trans h0v1.le hu.1), le_trans hu.2 hv21.le⟩
    have hv1_mem : v₁ ∈ Icc M.a 1 := ⟨le_trans h0a h0v1.le, le_trans hv1v2.le hv21.le⟩
    have hv2_mem : v₂ ∈ Icc M.a 1 := ⟨le_trans h0a (le_trans h0v1.le hv1v2.le), hv21.le⟩
    have hF1 := M.F_strictMonoOn.monotoneOn hv1_mem hu_mem hu.1
    have hF2 := M.F_strictMonoOn.monotoneOn hu_mem hv2_mem hu.2
    have hlo : 1 - q₀ ≤ askingFriv M 0 e u := by
      rw [← hFriv1]; unfold askingFriv
      have := div_le_div_of_nonneg_right (by linarith : M.F v₂ - M.F u ≤ M.F v₂ - M.F v₁) M.m_sub_one_pos_real.le
      linarith
    have hhi : askingFriv M 0 e u ≤ 1 - q₁ := by
      unfold askingFriv
      have : 0 ≤ (M.F (askingV2 M 0 e) - M.F u) / ((M.m : ℝ) - 1) :=
        div_nonneg (sub_nonneg.mpr hF2) M.m_sub_one_pos_real.le
      linarith only [this]
    exact ⟨pow_le_pow_left₀ (by linarith) hlo _, pow_le_pow_left₀ (by linarith) hhi _⟩
  have hcontFriv : ContinuousOn (fun u => askingFriv M 0 e u ^ (M.n - 1)) (Icc v₁ v₂) := by
    have hF_sub := M.F_continuousOn.mono (Icc_subset_Icc (le_trans h0a h0v1.le) hv21.le)
    unfold askingFriv; fun_prop
  have hcomp : ∀ v ∈ Icc M.a 1, ∀ j : Fin M.m, j ≠ seller0 M →
      (v ∉ Ioo v₁ v₂ → surplus M (prof (seller0 M)) (effDist M θ (seller0 M)) v =
          surplus M (prof j) (effDist M θ j) v) ∧
      (surplus M (prof (seller0 M)) (effDist M θ (seller0 M)) v ≤
          surplus M (prof j) (effDist M θ j) v) := by
    intro v hv j hj
    have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
    have hp0 : prof (seller0 M) = askingMech 0 β le_rfl h0β hβ1 := by simp [prof, askingProfile]
    have hpj : prof j = SPA 0 le_rfl (le_trans h0β.le hβ1) := by simp [prof, askingProfile, hj]
    rw [hp0, hpj]
    have hs0 := surplus_askingVisit_seller0_zero M ha0 he0 heq hv0 hv.2 h0β hβ1
    have hsj := surplus_askingVisit_rival_zero M ha0 he0 heq hj hv0 hv.2
    rw [hs0, hsj]
    by_cases hvv1 : v ≤ v₁
    · simp [show v ≤ askingBeta M 0 e from le_trans hvv1 hv1β.le, show v ≤ askingV1 M 0 e from hvv1]
    · push Not at hvv1
      by_cases hvv2 : v < v₂
      · refine ⟨fun hnot => absurd ⟨hvv1, hvv2⟩ hnot, ?_⟩
        simp only [show ¬v ≤ askingV1 M 0 e from not_le.mpr hvv1,
          show v ≤ askingV2 M 0 e from hvv2.le, ↓reduceIte]
        by_cases hvβ : v ≤ β
        · simp only [show v ≤ askingBeta M 0 e from hvβ, ↓reduceIte]
          have hint : IntervalIntegrable (fun u => askingFriv M 0 e u ^ (M.n - 1)) volume v₁ v :=
            (hcontFriv.mono (by rw [uIcc_of_le hvv1.le]; exact Icc_subset_Icc le_rfl hvv2.le)).intervalIntegrable
          have hle : (v - v₁) * barx ≤ ∫ u in v₁..v, askingFriv M 0 e u ^ (M.n - 1) := by
            have hc' : ∫ _ in v₁..v, barx ∂volume = (v - v₁) * barx := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [← hc']
            exact intervalIntegral.integral_mono_on hvv1.le intervalIntegrable_const hint
              (fun u hu => (hFriv_range u ⟨hu.1, le_trans hu.2 hvv2.le⟩).1)
          linarith
        · push Not at hvβ
          simp only [show ¬v ≤ askingBeta M 0 e from not_le.mpr hvβ, ↓reduceIte]
          have hint1 : IntervalIntegrable (fun u => askingFriv M 0 e u ^ (M.n - 1)) volume v₁ v :=
            (hcontFriv.mono (by rw [uIcc_of_le hvv1.le]; exact Icc_subset_Icc le_rfl hvv2.le)).intervalIntegrable
          have hint2 : IntervalIntegrable (fun u => askingFriv M 0 e u ^ (M.n - 1)) volume v v₂ :=
            (hcontFriv.mono (by rw [uIcc_of_le hvv2.le]; exact Icc_subset_Icc hvv1.le le_rfl)).intervalIntegrable
          have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          have hle : ∫ u in v..v₂, askingFriv M 0 e u ^ (M.n - 1) ≤ (v₂ - v) * (1 - q₁) ^ (M.n - 1) := by
            have hc' : ∫ _ in v..v₂, (1 - q₁) ^ (M.n - 1) ∂volume = (v₂ - v) * (1 - q₁) ^ (M.n - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [← hc']
            exact intervalIntegral.integral_mono_on hvv2.le hint2 intervalIntegrable_const
              (fun u hu => (hFriv_range u ⟨le_trans hvv1.le hu.1, hu.2⟩).2)
          linarith [hbal]
      · push Not at hvv2
        have hvβ' : ¬v ≤ askingBeta M 0 e := not_le.mpr (lt_of_lt_of_le hβv2 hvv2)
        have hv1' : ¬v ≤ askingV1 M 0 e := not_le.mpr hvv1
        rcases eq_or_lt_of_le hvv2 with rfl | hgt
        · simp only [hvβ', hv1', show v₂ ≤ askingV2 M 0 e from le_rfl, ↓reduceIte]
          exact ⟨fun _ => hbal, hbal.le⟩
        · have hv2' : ¬v ≤ askingV2 M 0 e := not_le.mpr hgt
          simp only [hvβ', hv1', hv2', ↓reduceIte]
          have heq : askingBeta M 0 e * askingBarX M 0 e +
              (askingV2 M 0 e - askingBeta M 0 e) * (1 - askingQ1 M 0 e) ^ (M.n - 1) +
              ∫ u in askingV2 M 0 e..v, M.A u ^ (M.n - 1) =
              askingV1 M 0 e * askingBarX M 0 e +
              (∫ u in askingV1 M 0 e..askingV2 M 0 e, askingFriv M 0 e u ^ (M.n - 1)) +
              ∫ u in askingV2 M 0 e..v, M.A u ^ (M.n - 1) := by linarith [hbal]
          exact ⟨fun _ => heq, heq.le⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
  have hriv_eq : ∀ j₁ j₂ : Fin M.m, j₁ ≠ seller0 M → j₂ ≠ seller0 M →
      surplus M (prof j₁) (effDist M θ j₁) v = surplus M (prof j₂) (effDist M θ j₂) v := by
    intro j₁ j₂ hj₁ hj₂
    have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
    have hp1 : prof j₁ = SPA 0 le_rfl (le_trans h0β.le hβ1) := by simp [prof, askingProfile, hj₁]
    have hp2 : prof j₂ = SPA 0 le_rfl (le_trans h0β.le hβ1) := by simp [prof, askingProfile, hj₂]
    rw [hp1, hp2, surplus_askingVisit_rival_zero M ha0 he0 heq hj₁ hv0 hv.2,
      surplus_askingVisit_rival_zero M ha0 he0 heq hj₂ hv0 hv.2]
  by_cases hj0 : j = seller0 M
  · subst hj0
    by_cases hk0 : k = seller0 M
    · subst hk0; exact le_rfl
    · have hnot : v ∉ Ioo v₁ v₂ := by
        intro hmem
        have hθ0 : θ.θ (seller0 M) v = 0 := by
          dsimp [θ]; unfold askingVisit; dsimp
          have h1 : ¬((0 : ℝ) ≤ v ∧ v ≤ askingV1 M 0 e) := fun h => by linarith [h.2, hmem.1]
          have h2 : askingV1 M 0 e < v ∧ v < askingV2 M 0 e := hmem
          simp [h1, h2]
        linarith
      exact ((hcomp v hv k hk0).1 hnot).symm.le
  · by_cases hk0 : k = seller0 M
    · subst hk0; exact (hcomp v hv j hj0).2
    · exact (hriv_eq k j hk0 hj0).le

/-- Exact revenue gain of `(0, {(0, β(e))})` over `SPA(0)^m` when `M.a = 0`. -/
lemma askingZero_revGain_eq (M : Market) (ha0 : M.a = 0)
    {e : ℝ} (he0 : 0 < e) (heq : e < qRho M 0)
    (h0β : 0 < askingBeta M 0 e) (hβ1 : askingBeta M 0 e ≤ 1) :
    sellerRev M (askingMech 0 (askingBeta M 0 e) le_rfl h0β hβ1) (askingVisit M 0 e) (seller0 M) -
      sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M) =
    (M.n : ℝ) * ((M.n : ℝ) - 1) * askingQ1 M 0 e *
        (∫ v in askingV1 M 0 e..askingV2 M 0 e,
          v * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1))) -
      (M.n : ℝ) * ((M.n : ℝ) - 1) *
        (∫ v in (0 : ℝ)..askingV2 M 0 e,
          v * (1 - M.A v) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ))) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hc := asking_coords M h0a zero_lt_one he0 heq
  rcases hc with ⟨_, _, _, _, _, h0v1, hv1v2, hv21, hFv1, _, hAv2, hFriv1, hFriv2, hbarx, hv1β, hβv2⟩
  set β := askingBeta M 0 e
  set v₁ := askingV1 M 0 e
  set v₂ := askingV2 M 0 e
  set q₁ := askingQ1 M 0 e
  set q₀ := askingQ0 M 0 e
  set t₀ := askingT0 M 0 e
  set mech := askingMech 0 β le_rfl h0β hβ1
  set θ := askingVisit M 0 e
  set barx := askingBarX M 0 e
  set s_unif : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, M.A u ^ (M.n - 1)
  set s_dev_v2 : ℝ := v₁ * barx + ∫ u in v₁..v₂, askingFriv M 0 e u ^ (M.n - 1)
  have hbal := askingBeta_balance M h0a zero_lt_one he0 heq
  simp only [sub_zero] at hbal
  have h0v2 : (0 : ℝ) ≤ v₂ := by linarith
  have hcontA : ContinuousOn (fun u => M.A u ^ (M.n - 1)) (Icc M.a 1) := M.A_continuousOn.pow _
  have hcont_s_top : ContinuousOn (fun v => ∫ u in v₂..v, M.A u ^ (M.n - 1)) (Icc v₂ 1) :=
    continuousOn_primitive_Icc hv21.le (hcontA.mono (Icc_subset_Icc (le_trans h0a h0v2) le_rfl))
  have hcont_s_unif : ContinuousOn s_unif (Icc 0 1) :=
    continuousOn_primitive_Icc zero_le_one (hcontA.mono (Icc_subset_Icc h0a le_rfl))
  let g_top : ℝ → ℝ := fun v => (v * M.A v ^ (M.n - 1) - ∫ u in v₂..v, M.A u ^ (M.n - 1)) * (1 / (M.m : ℝ)) * M.f v
  have hg_top_int : IntervalIntegrable g_top volume v₂ 1 := by
    have hcont : ContinuousOn g_top (Icc v₂ 1) :=
      (((continuousOn_id.mul (hcontA.mono (Icc_subset_Icc (le_trans h0a h0v2) le_rfl))).sub hcont_s_top).mul
        continuousOn_const).mul (M.hf_cont.mono (Icc_subset_Icc (le_trans h0a h0v2) le_rfl))
    exact (hcont.mono (by rw [uIcc_of_le hv21.le])).intervalIntegrable
  have hf_top_int : IntervalIntegrable (fun v => (1 / (M.m : ℝ)) * M.f v) volume v₂ 1 :=
    ((M.hf_cont.mono (by rw [uIcc_of_le hv21.le]; exact Icc_subset_Icc (le_trans h0a h0v2) le_rfl)).intervalIntegrable).const_mul _
  have hI_f_top : ∫ v in v₂..1, (1 / (M.m : ℝ)) * M.f v = q₁ := by
    rw [intervalIntegral.integral_const_mul, ← M.F_sub_eq_integral (le_trans h0a h0v2) hv21.le le_rfl, M.hF_1]
    have h1 : 1 - (1 - M.F v₂) / (M.m : ℝ) = 1 - q₁ := hAv2
    have h2 : 1 / (M.m : ℝ) * (1 - M.F v₂) = (1 - M.F v₂) / (M.m : ℝ) := by ring
    linarith
  have hF0_0 : effDist M θ (seller0 M) 0 = 1 - t₀ := by
    dsimp [θ]
    rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq le_rfl zero_le_one]
    simp only [show (0 : ℝ) ≤ askingV1 M 0 e from h0v1.le, ↓reduceIte]
    change 1 - askingQ1 M 0 e - (M.F v₁ - M.F 0) = 1 - t₀
    rw [hFv1]; dsimp [t₀]; unfold askingT0; ring
  have hF0_β : effDist M θ (seller0 M) β = 1 - q₁ := by
    dsimp [θ]
    rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq h0β.le hβ1]
    simp only [show ¬β ≤ askingV1 M 0 e from not_le.mpr hv1β,
      show β ≤ askingV2 M 0 e from hβv2.le, ↓reduceIte]; rfl
  have hR_dev : sellerRev M mech θ (seller0 M) =
      (M.n : ℝ) * ((∫ v in v₂..1, g_top v) - s_dev_v2 * q₁) := by
    unfold sellerRev; rw [ha0]; congr 1
    let fn : ℝ → ℝ := fun v => payment M mech (effDist M θ (seller0 M)) v * θ.θ (seller0 M) v * M.f v
    have h_0v1 : ∀ v ∈ Ioo (0 : ℝ) v₁, fn v = 0 := by
      intro v hv; dsimp [fn]; unfold payment
      have hall : alloc M mech (effDist M θ (seller0 M)) v = barx := by
        unfold alloc mech askingMech; dsimp
        simp only [not_lt.mpr hv.1.le, hv.1, lt_trans hv.2 hv1β, and_self, decide_true,
          List.find?_cons_of_pos, ↓reduceIte]
        rw [hF0_0, hF0_β]; exact hbarx.symm
      have hsurp : surplus M mech (effDist M θ (seller0 M)) v = v * barx := by
        rw [surplus_askingVisit_seller0_zero M ha0 he0 heq hv.1.le
          (le_trans hv.2.le (le_trans hv1v2.le hv21.le)) h0β hβ1]
        simp only [show v ≤ askingBeta M 0 e from le_trans hv.2.le hv1β.le, ↓reduceIte]; rfl
      rw [hall, hsurp]; ring
    have h_v1v2 : ∀ v ∈ Ioo v₁ v₂, fn v = 0 := by
      intro v hv; dsimp [fn]
      have hθ0 : θ.θ (seller0 M) v = 0 := by
        dsimp [θ]; unfold askingVisit; dsimp
        have h1 : ¬((0 : ℝ) ≤ v ∧ v ≤ askingV1 M 0 e) := fun h => by linarith [h.2, hv.1]
        have h2 : askingV1 M 0 e < v ∧ v < askingV2 M 0 e := hv
        simp [h1, h2]
      rw [hθ0]; ring
    have h_v21 : ∀ v ∈ Ioo v₂ 1, fn v = g_top v - s_dev_v2 * ((1 / (M.m : ℝ)) * M.f v) := by
      intro v hv; dsimp [fn, g_top]; unfold payment
      have hv_gt_0 : (0 : ℝ) < v := lt_of_le_of_lt h0v2 hv.1
      have hall : alloc M mech (effDist M θ (seller0 M)) v = M.A v ^ (M.n - 1) := by
        unfold alloc mech askingMech; dsimp
        have hnot : ¬(0 < v ∧ v < β) := fun h => by linarith [h.2, hv.1, hβv2]
        simp only [not_lt.mpr hv_gt_0.le, hnot, decide_false, List.find?_cons_of_neg,
          List.find?_nil, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
        rw [effDist_askingVisit_seller0 M h0a zero_lt_one he0 heq hv_gt_0.le hv.2.le]
        simp only [show ¬v ≤ askingV1 M 0 e from not_le.mpr (lt_trans hv1v2 hv.1),
          show ¬v ≤ askingV2 M 0 e from not_le.mpr hv.1, ↓reduceIte]
      have hsurp : surplus M mech (effDist M θ (seller0 M)) v =
          s_dev_v2 + ∫ u in v₂..v, M.A u ^ (M.n - 1) := by
        rw [surplus_askingVisit_seller0_zero M ha0 he0 heq hv_gt_0.le hv.2.le h0β hβ1]
        simp only [show ¬v ≤ askingBeta M 0 e from not_le.mpr (lt_trans hβv2 hv.1),
          show ¬v ≤ askingV2 M 0 e from not_le.mpr hv.1, ↓reduceIte]
        dsimp [s_dev_v2]; linarith [hbal]
      have hθm : θ.θ (seller0 M) v = 1 / (M.m : ℝ) := by
        dsimp [θ]; unfold askingVisit; dsimp
        have h1 : ¬((0 : ℝ) ≤ v ∧ v ≤ askingV1 M 0 e) := fun h => by linarith [h.2, hv.1, hv1v2]
        have h2 : ¬(askingV1 M 0 e < v ∧ v < askingV2 M 0 e) := fun h => by linarith [h.2, hv.1]
        simp [h1, h2]
      rw [hall, hsurp, hθm]; ring
    have hi_0v1 : IntervalIntegrable fn volume 0 v₁ := (intervalIntegrable_congr_Ioo h0v1.le h_0v1).mpr intervalIntegrable_const
    have hi_v1v2 : IntervalIntegrable fn volume v₁ v₂ := (intervalIntegrable_congr_Ioo hv1v2.le h_v1v2).mpr intervalIntegrable_const
    have hi_v21 : IntervalIntegrable fn volume v₂ 1 :=
      (intervalIntegrable_congr_Ioo hv21.le h_v21).mpr (hg_top_int.sub (hf_top_int.const_mul _))
    change ∫ v in (0 : ℝ)..1, fn v = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi_0v1.trans hi_v1v2) hi_v21,
      ← intervalIntegral.integral_add_adjacent_intervals hi_0v1 hi_v1v2,
      intervalIntegral_congr_Ioo h0v1.le h_0v1, intervalIntegral_congr_Ioo hv1v2.le h_v1v2,
      intervalIntegral.integral_zero, intervalIntegral.integral_zero, zero_add, zero_add,
      intervalIntegral_congr_Ioo hv21.le h_v21, intervalIntegral.integral_sub hg_top_int (hf_top_int.const_mul _),
      intervalIntegral.integral_const_mul, hI_f_top]
  have hR_unif : sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M) =
      (M.n : ℝ) * ((∫ v in (0 : ℝ)..v₂, (v * M.A v ^ (M.n - 1) - s_unif v) * (M.f v / (M.m : ℝ))) +
        (∫ v in v₂..1, g_top v) - s_unif v₂ * q₁) := by
    unfold sellerRev; rw [ha0]; congr 1
    let fn : ℝ → ℝ := fun v => payment M (SPA 0 le_rfl zero_le_one) (effDist M (unifVisit M) (seller0 M)) v *
      (unifVisit M).θ (seller0 M) v * M.f v
    have h_0v2 : ∀ v ∈ Ioo (0 : ℝ) v₂, fn v = (v * M.A v ^ (M.n - 1) - s_unif v) * (M.f v / (M.m : ℝ)) := by
      intro v hv; dsimp [fn]; unfold payment
      rw [alloc_SPA_unif M le_rfl zero_le_one h0a (seller0 M) (le_trans hv.2.le hv21.le),
        surplus_SPA_unif M le_rfl zero_le_one h0a (seller0 M) hv.1.le (le_trans hv.2.le hv21.le)]
      simp only [not_lt.mpr hv.1.le, not_le.mpr hv.1, ↓reduceIte]
      dsimp [unifVisit, s_unif]; ring
    have h_v21 : ∀ v ∈ Ioo v₂ 1, fn v = g_top v - s_unif v₂ * ((1 / (M.m : ℝ)) * M.f v) := by
      intro v hv; dsimp [fn, g_top]; unfold payment
      have hv_gt_0 : (0 : ℝ) < v := lt_of_le_of_lt h0v2 hv.1
      rw [alloc_SPA_unif M le_rfl zero_le_one h0a (seller0 M) hv.2.le,
        surplus_SPA_unif M le_rfl zero_le_one h0a (seller0 M) hv_gt_0.le hv.2.le]
      simp only [not_lt.mpr hv_gt_0.le, not_le.mpr hv_gt_0, ↓reduceIte]
      have hsplit : ∫ u in (0 : ℝ)..v, M.A u ^ (M.n - 1) = s_unif v₂ + ∫ u in v₂..v, M.A u ^ (M.n - 1) := by
        dsimp [s_unif]
        exact (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          ((hcontA.mono (by rw [uIcc_of_le h0v2]; exact Icc_subset_Icc h0a hv21.le)).intervalIntegrable)
          ((hcontA.mono (by rw [uIcc_of_le hv.1.le]; exact Icc_subset_Icc (le_trans h0a h0v2) hv.2.le)).intervalIntegrable)).symm
      rw [hsplit]; dsimp [unifVisit]; ring
    have hcont_mid : ContinuousOn (fun v => (v * M.A v ^ (M.n - 1) - s_unif v) * (M.f v / (M.m : ℝ))) (Icc 0 v₂) :=
      ((continuousOn_id.mul (hcontA.mono (Icc_subset_Icc h0a hv21.le))).sub
        (hcont_s_unif.mono (Icc_subset_Icc le_rfl hv21.le))).mul
        ((M.hf_cont.mono (Icc_subset_Icc h0a hv21.le)).div_const _)
    have hi_0v2 : IntervalIntegrable fn volume 0 v₂ :=
      (intervalIntegrable_congr_Ioo h0v2 h_0v2).mpr (hcont_mid.mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have hi_v21 : IntervalIntegrable fn volume v₂ 1 :=
      (intervalIntegrable_congr_Ioo hv21.le h_v21).mpr (hg_top_int.sub (hf_top_int.const_mul _))
    change ∫ v in (0 : ℝ)..1, fn v = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_0v2 hi_v21,
      intervalIntegral_congr_Ioo h0v2 h_0v2, intervalIntegral_congr_Ioo hv21.le h_v21,
      intervalIntegral.integral_sub hg_top_int (hf_top_int.const_mul _),
      intervalIntegral.integral_const_mul, hI_f_top]
    ring
  have hIBP_A : s_unif v₂ * q₁ + ∫ v in (0 : ℝ)..v₂, s_unif v * (M.f v / (M.m : ℝ)) =
      ∫ v in (0 : ℝ)..v₂, (1 - M.A v) * M.A v ^ (M.n - 1) := by
    have hs_deriv : ∀ v ∈ Ioo (0 : ℝ) v₂, HasDerivAt s_unif (M.A v ^ (M.n - 1)) v :=
      fun v hv => integral_hasDerivAt_right_of_continuousOn (hcontA.mono (Icc_subset_Icc h0a hv21.le)) hv
    have h1A_deriv : ∀ v ∈ Ioo (0 : ℝ) v₂, HasDerivAt (fun v => 1 - M.A v) (-(M.f v / (M.m : ℝ))) v := by
      intro v hv
      have := (hasDerivAt_const v (1 : ℝ)).sub (M.A_deriv_open ⟨lt_of_le_of_lt h0a hv.1, lt_trans hv.2 hv21⟩)
      convert this using 1; ring
    have h1A_cont : ContinuousOn (fun v => 1 - M.A v) (Icc 0 v₂) :=
      continuousOn_const.sub (M.A_continuousOn.mono (Icc_subset_Icc h0a hv21.le))
    have hibp := ibp_of_hasDerivAt_of_le h0v2 h1A_cont (hcont_s_unif.mono (Icc_subset_Icc le_rfl hv21.le))
      h1A_deriv hs_deriv
      ((((M.hf_cont.mono (Icc_subset_Icc h0a hv21.le)).div_const _).neg.mul
        (hcont_s_unif.mono (Icc_subset_Icc le_rfl hv21.le))).mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
      ((h1A_cont.mul (hcontA.mono (Icc_subset_Icc h0a hv21.le))).mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have hs_0 : s_unif 0 = 0 := intervalIntegral.integral_same
    have h1A_v2 : 1 - M.A v₂ = q₁ := by linarith [hAv2]
    have hneg_int : ∫ x in (0 : ℝ)..v₂, -(M.f x / (M.m : ℝ)) * s_unif x =
        -(∫ x in (0 : ℝ)..v₂, s_unif x * (M.f x / (M.m : ℝ))) := by
      have heq' : (fun x => -(M.f x / (M.m : ℝ)) * s_unif x) = fun x => -(s_unif x * (M.f x / (M.m : ℝ))) := by
        ext x; ring
      rw [heq', intervalIntegral.integral_neg]
    rw [hs_0, h1A_v2, mul_zero, sub_zero, hneg_int] at hibp
    linarith
  have hIBP_B : (∫ v in (0 : ℝ)..v₂, (1 - M.A v) * M.A v ^ (M.n - 1)) -
      (∫ v in (0 : ℝ)..v₂, v * M.A v ^ (M.n - 1) * (M.f v / (M.m : ℝ))) =
      v₂ * q₁ * (1 - q₁) ^ (M.n - 1) -
      ((M.n : ℝ) - 1) * ∫ v in (0 : ℝ)..v₂, v * (1 - M.A v) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ)) := by
    let u : ℝ → ℝ := fun v => v * (1 - M.A v)
    let w : ℝ → ℝ := fun v => M.A v ^ (M.n - 1)
    have hu_deriv : ∀ v ∈ Ioo (0 : ℝ) v₂, HasDerivAt u ((1 - M.A v) - v * (M.f v / (M.m : ℝ))) v := by
      intro v hv
      have h1 := (hasDerivAt_id v).mul ((hasDerivAt_const v (1 : ℝ)).sub
        (M.A_deriv_open ⟨lt_of_le_of_lt h0a hv.1, lt_trans hv.2 hv21⟩))
      convert h1 using 1
      · ext x; simp [u]
      · simp only [Pi.sub_apply, id_eq]; ring
    have hw_deriv : ∀ v ∈ Ioo (0 : ℝ) v₂, HasDerivAt w (((M.n : ℝ) - 1) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ))) v := by
      intro v hv
      have h1 := (M.A_deriv_open ⟨lt_of_le_of_lt h0a hv.1, lt_trans hv.2 hv21⟩).pow (M.n - 1)
      have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
      rw [hcast, show M.n - 1 - 1 = M.n - 2 by omega] at h1
      exact h1
    have hA_sub := M.A_continuousOn.mono (Icc_subset_Icc h0a hv21.le)
    have hf_sub := M.hf_cont.mono (Icc_subset_Icc h0a hv21.le)
    have hi1 : IntervalIntegrable (fun v => (1 - M.A v) * M.A v ^ (M.n - 1)) volume 0 v₂ :=
      (((continuousOn_const.sub hA_sub).mul (hA_sub.pow _)).mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun v => v * M.A v ^ (M.n - 1) * (M.f v / (M.m : ℝ))) volume 0 v₂ :=
      (((continuousOn_id.mul (hA_sub.pow _)).mul (hf_sub.div_const _)).mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have hi3 : IntervalIntegrable (fun v => v * (1 - M.A v) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ))) volume 0 v₂ :=
      ((((continuousOn_id.mul (continuousOn_const.sub hA_sub)).mul (hA_sub.pow _)).mul (hf_sub.div_const _)).mono
        (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have heq1 : (fun x => ((1 - M.A x) - x * (M.f x / (M.m : ℝ))) * w x) =
        fun x => (1 - M.A x) * M.A x ^ (M.n - 1) - x * M.A x ^ (M.n - 1) * (M.f x / (M.m : ℝ)) := by
      ext x; dsimp [w]; ring
    have heq2 : (fun x => u x * (((M.n : ℝ) - 1) * M.A x ^ (M.n - 2) * (M.f x / (M.m : ℝ)))) =
        fun x => ((M.n : ℝ) - 1) * (x * (1 - M.A x) * M.A x ^ (M.n - 2) * (M.f x / (M.m : ℝ))) := by
      ext x; dsimp [u]; ring
    have hu_cont : ContinuousOn u (Icc 0 v₂) := continuousOn_id.mul (continuousOn_const.sub hA_sub)
    have hw_cont : ContinuousOn w (Icc 0 v₂) := hA_sub.pow (M.n - 1)
    have hibp := ibp_of_hasDerivAt_of_le h0v2 hu_cont hw_cont
      hu_deriv hw_deriv (by rw [heq1]; exact hi1.sub hi2) (by rw [heq2]; exact hi3.const_mul _)
    rw [heq1, intervalIntegral.integral_sub hi1 hi2, heq2, intervalIntegral.integral_const_mul] at hibp
    dsimp [u, w] at hibp
    have h1A_v2 : 1 - M.A v₂ = q₁ := by linarith [hAv2]
    rw [h1A_v2, hAv2, zero_mul, zero_mul, sub_zero] at hibp
    linarith
  have hIBP_C : s_dev_v2 = v₂ * (1 - q₁) ^ (M.n - 1) -
      ((M.n : ℝ) - 1) * ∫ v in v₁..v₂, v * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1)) := by
    have hF_sub := M.F_continuousOn.mono (Icc_subset_Icc (le_trans h0a h0v1.le) hv21.le)
    have hf_sub := M.hf_cont.mono (Icc_subset_Icc (le_trans h0a h0v1.le) hv21.le)
    have hFriv_cont : ContinuousOn (askingFriv M 0 e) (Icc v₁ v₂) := by unfold askingFriv; fun_prop
    have hFriv_deriv : ∀ v ∈ Ioo v₁ v₂, HasDerivAt (fun v => askingFriv M 0 e v ^ (M.n - 1))
        (((M.n : ℝ) - 1) * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1))) v := by
      intro v hv
      have h1 : HasDerivAt (askingFriv M 0 e) (M.f v / ((M.m : ℝ) - 1)) v := by
        unfold askingFriv
        have h := ((hasDerivAt_const v (M.F v₂)).sub
          (M.hF_deriv_open v ⟨lt_of_le_of_lt h0a (lt_trans h0v1 hv.1), lt_trans hv.2 hv21⟩)).div_const ((M.m : ℝ) - 1)
        convert (hasDerivAt_const v (1 - q₁)).sub h using 1; ring
      have h2 := h1.pow (M.n - 1)
      have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
        rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
      rw [hcast, show M.n - 1 - 1 = M.n - 2 by omega] at h2
      exact h2
    have hi1 : IntervalIntegrable (fun v => askingFriv M 0 e v ^ (M.n - 1)) volume v₁ v₂ :=
      ((hFriv_cont.pow _).mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable
    have hi2 : IntervalIntegrable (fun v => v * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1))) volume v₁ v₂ :=
      (((continuousOn_id.mul (hFriv_cont.pow _)).mul (hf_sub.div_const _)).mono (by rw [uIcc_of_le hv1v2.le])).intervalIntegrable
    have heq2 : (fun x => id x * (((M.n : ℝ) - 1) * askingFriv M 0 e x ^ (M.n - 2) * (M.f x / ((M.m : ℝ) - 1)))) =
        fun x => ((M.n : ℝ) - 1) * (x * askingFriv M 0 e x ^ (M.n - 2) * (M.f x / ((M.m : ℝ) - 1))) := by ext x; dsimp; ring
    have hFp_cont : ContinuousOn (fun v => askingFriv M 0 e v ^ (M.n - 1)) (Icc v₁ v₂) := hFriv_cont.pow _
    have hibp := ibp_of_hasDerivAt_of_le hv1v2.le continuousOn_id hFp_cont
      (fun v _ => hasDerivAt_id v) hFriv_deriv (by simpa using hi1) (by rw [heq2]; exact hi2.const_mul _)
    rw [heq2, intervalIntegral.integral_const_mul] at hibp
    simp only [one_mul, id_eq] at hibp
    rw [hFriv2, hFriv1] at hibp
    dsimp [s_dev_v2, barx]; unfold askingBarX; linarith
  have hsplit_unif : ∫ v in (0 : ℝ)..v₂, (v * M.A v ^ (M.n - 1) - s_unif v) * (M.f v / (M.m : ℝ)) =
      (∫ v in (0 : ℝ)..v₂, v * M.A v ^ (M.n - 1) * (M.f v / (M.m : ℝ))) -
      (∫ v in (0 : ℝ)..v₂, s_unif v * (M.f v / (M.m : ℝ))) := by
    have hA_sub := M.A_continuousOn.mono (Icc_subset_Icc h0a hv21.le)
    have hf_sub := M.hf_cont.mono (Icc_subset_Icc h0a hv21.le)
    have hs_sub := hcont_s_unif.mono (Icc_subset_Icc le_rfl hv21.le)
    have h1 : IntervalIntegrable (fun v => v * M.A v ^ (M.n - 1) * (M.f v / (M.m : ℝ))) volume 0 v₂ :=
      (((continuousOn_id.mul (hA_sub.pow _)).mul (hf_sub.div_const _)).mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have h2 : IntervalIntegrable (fun v => s_unif v * (M.f v / (M.m : ℝ))) volume 0 v₂ :=
      ((hs_sub.mul (hf_sub.div_const _)).mono (by rw [uIcc_of_le h0v2])).intervalIntegrable
    have heq' : (fun v => (v * M.A v ^ (M.n - 1) - s_unif v) * (M.f v / (M.m : ℝ))) =
        fun v => v * M.A v ^ (M.n - 1) * (M.f v / (M.m : ℝ)) - s_unif v * (M.f v / (M.m : ℝ)) := by ext v; ring
    rw [heq', intervalIntegral.integral_sub h1 h2]
  rw [hR_dev, hR_unif, hsplit_unif]
  linear_combination (M.n : ℝ) * hIBP_A + (M.n : ℝ) * hIBP_B - (M.n : ℝ) * q₁ * hIBP_C

/-- Unique inversion `y ↦ e(y) ∈ (y, m * y)` solving `askingPhi M 0 e y = 0` for `y ∈ (0, 1 / m)`. -/
private lemma exists_unique_askingZeroE (M : Market) (ha0 : M.a = 0)
    {y : ℝ} (hy0 : 0 < y) (hym : y < 1 / (M.m : ℝ)) :
    ∃! e, e ∈ Ioo y ((M.m : ℝ) * y) ∧ askingPhi M 0 e y = 0 := by
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hmR : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hq0 : qRho M 0 = 1 / (M.m : ℝ) := by unfold qRho; rw [← ha0, M.hF_a, sub_zero]
  have hle : y ≤ (M.m : ℝ) * y := by nlinarith
  have hmono : StrictMonoOn (fun e => askingPhi M 0 e y) (Icc y ((M.m : ℝ) * y)) := by
    intro e₁ he₁ e₂ he₂ hlt
    unfold askingPhi; rw [hq0]
    have hq0_pos : 0 ≤ 1 - (1 / (M.m : ℝ) + (y - e₁) / ((M.m : ℝ) - 1)) := by
      have h1 : (y - e₁) / ((M.m : ℝ) - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [he₁.1]) hm1.le
      have h2 : 1 / (M.m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hmR
      linarith
    have hq0_lt : 1 - (1 / (M.m : ℝ) + (y - e₁) / ((M.m : ℝ) - 1)) <
        1 - (1 / (M.m : ℝ) + (y - e₂) / ((M.m : ℝ) - 1)) := by
      have : (y - e₂) / ((M.m : ℝ) - 1) < (y - e₁) / ((M.m : ℝ) - 1) :=
        div_lt_div_of_pos_right (by linarith) hm1
      linarith
    have hpow := pow_lt_pow_left₀ hq0_lt hq0_pos M.n_sub_one_ne_zero
    have h1t_pos : 0 < 1 - (1 / (M.m : ℝ) - y + e₂) := by
      have hmy : (M.m : ℝ) * y < 1 := (lt_div_iff₀ hm).mp hym |> fun h => by linarith
      have : ((M.m : ℝ) - 1) * y < 1 - 1 / (M.m : ℝ) := by
        have hm1_eq : 1 - 1 / (M.m : ℝ) = ((M.m : ℝ) - 1) / (M.m : ℝ) := by field_simp [hm.ne']
        rw [hm1_eq, lt_div_iff₀ hm]; nlinarith
      linarith [he₂.2]
    have h1q_pos : 0 < 1 - (1 / (M.m : ℝ) - y) := by linarith [he₂.1]
    have hpool : poolAvg M.n (1 - (1 / (M.m : ℝ) - y + e₂)) (1 - (1 / (M.m : ℝ) - y)) <
        poolAvg M.n (1 - (1 / (M.m : ℝ) - y + e₁)) (1 - (1 / (M.m : ℝ) - y)) := by
      rw [poolAvg_eq_sum M.n (by have := M.hn; omega), poolAvg_eq_sum M.n (by have := M.hn; omega)]
      apply div_lt_div_of_pos_right _ M.n_pos_real
      apply Finset.sum_lt_sum
      · intro k _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1t_pos.le (by linarith) k) (pow_nonneg h1q_pos.le _)
      · refine ⟨1, Finset.mem_range.mpr (by have := M.hn; omega), ?_⟩
        simp only [pow_one]
        exact mul_lt_mul_of_pos_right (by linarith) (pow_pos h1q_pos _)
    linarith
  have hcont : ContinuousOn (fun e => askingPhi M 0 e y) (Icc y ((M.m : ℝ) * y)) := by
    have hc : Continuous (fun e => askingPhi M 0 e y) := by
      unfold askingPhi
      have hp := poolAvg_continuous M.n (by have := M.hn; omega)
      have h1 : Continuous (fun e : ℝ => (1 - (qRho M 0 + (y - e) / ((M.m : ℝ) - 1))) ^ (M.n - 1)) := by fun_prop
      have h2 : Continuous (fun e : ℝ => poolAvg M.n (1 - (qRho M 0 - y + e)) (1 - (qRho M 0 - y))) :=
        hp.comp (Continuous.prodMk (by fun_prop) continuous_const)
      exact h1.sub h2
    exact hc.continuousOn
  have hneg : askingPhi M 0 y y < 0 := by
    unfold askingPhi; rw [hq0, sub_self, zero_div, add_zero, show 1 / (M.m : ℝ) - y + y = 1 / (M.m : ℝ) by ring]
    have hx : 0 ≤ 1 - 1 / (M.m : ℝ) := by
      have : 1 / (M.m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hmR; linarith
    have hb := poolAvg_strict_bounds M.hn hx (by linarith : 1 - 1 / (M.m : ℝ) < 1 - (1 / (M.m : ℝ) - y))
    linarith [hb.1]
  have hpos : 0 < askingPhi M 0 ((M.m : ℝ) * y) y := by
    unfold askingPhi; rw [hq0]
    have h1 : 1 / (M.m : ℝ) + (y - (M.m : ℝ) * y) / ((M.m : ℝ) - 1) = 1 / (M.m : ℝ) - y := by
      field_simp [hm1.ne']; ring
    rw [h1]
    have hx : 0 ≤ 1 - (1 / (M.m : ℝ) - y + (M.m : ℝ) * y) := by
      have hm1_eq : 1 - 1 / (M.m : ℝ) = ((M.m : ℝ) - 1) / (M.m : ℝ) := by field_simp [hm.ne']
      have : ((M.m : ℝ) - 1) * y < 1 - 1 / (M.m : ℝ) := by
        rw [hm1_eq, lt_div_iff₀ hm]; have := (lt_div_iff₀ hm).mp hym; nlinarith
      linarith
    have hb := poolAvg_strict_bounds M.hn hx
      (by nlinarith : 1 - (1 / (M.m : ℝ) - y + (M.m : ℝ) * y) < 1 - (1 / (M.m : ℝ) - y))
    linarith [hb.2]
  obtain ⟨e, he, hze⟩ := intermediate_value_Icc hle hcont ⟨hneg.le, hpos.le⟩
  have he_oo : e ∈ Ioo y ((M.m : ℝ) * y) := ⟨lt_of_le_of_ne he.1 (fun h => by rw [← h] at hze; linarith),
    lt_of_le_of_ne he.2 (fun h => by rw [h] at hze; linarith)⟩
  refine ⟨e, ⟨he_oo, hze⟩, ?_⟩
  rintro e' ⟨he', hze'⟩
  exact hmono.injOn (Ioo_subset_Icc_self he') he (hze'.trans hze.symm)

/-- Unique pooled mass `e(y)` inducing rival upper-tail traffic `q₁ = 1/m - y` at `ρ = a = 0`. -/
noncomputable def askingZeroE (M : Market) (y : ℝ) : ℝ :=
  if h : M.a = 0 ∧ 0 < y ∧ y < 1 / (M.m : ℝ) then
    (exists_unique_askingZeroE M h.1 h.2.1 h.2.2).choose
  else 0

private lemma askingZeroE_spec (M : Market) (ha0 : M.a = 0)
    {y : ℝ} (hy0 : 0 < y) (hym : y < 1 / (M.m : ℝ)) :
    askingZeroE M y ∈ Ioo y ((M.m : ℝ) * y) ∧ askingPhi M 0 (askingZeroE M y) y = 0 := by
  unfold askingZeroE
  simp only [ha0, hy0, hym, and_self, ↓reduceDIte]
  exact (exists_unique_askingZeroE M ha0 hy0 hym).choose_spec.1

private lemma askingZeroE_eq_askingY (M : Market) (ha0 : M.a = 0)
    {y : ℝ} (hy0 : 0 < y) (hy2 : y < 1 / ((M.m : ℝ) ^ 2)) :
    askingZeroE M y ∈ Ioo (0 : ℝ) (qRho M 0) ∧ askingY M 0 (askingZeroE M y) = y := by
  have hm := M.m_pos_real
  have hmR : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hym : y < 1 / (M.m : ℝ) := by
    have : 1 / (M.m : ℝ) ^ 2 < 1 / (M.m : ℝ) :=
      one_div_lt_one_div_of_lt hm (by nlinarith)
    linarith
  have hspec := askingZeroE_spec M ha0 hy0 hym
  have hq0 : qRho M 0 = 1 / (M.m : ℝ) := by unfold qRho; rw [← ha0, M.hF_a, sub_zero]
  have he_lt : askingZeroE M y < qRho M 0 := by
    rw [hq0]
    have h1 : (M.m : ℝ) * y < 1 / (M.m : ℝ) := by
      have := (lt_div_iff₀ (sq_pos_of_pos hm)).mp hy2
      rw [lt_div_iff₀ hm]; nlinarith
    linarith [hspec.1.2]
  have he_pos : 0 < askingZeroE M y := lt_trans hy0 hspec.1.1
  refine ⟨⟨he_pos, he_lt⟩, ?_⟩
  have hy_oo : y ∈ Ioo (askingZeroE M y / (M.m : ℝ)) (askingZeroE M y) :=
    ⟨(div_lt_iff₀ hm).mpr (by linarith [hspec.1.2]), hspec.1.1⟩
  exact ((exists_unique_askingY M ha0.le zero_lt_one he_pos he_lt).unique
    (askingY_spec M ha0.le zero_lt_one he_pos he_lt) ⟨hy_oo, hspec.2⟩)

/-- Reusable integral approximation: if `|g(v) - L * F(v)| ≤ ε * F(v)` on `(a, b)`, then
`|(∫_a^b g(v) f(v)) - L * ((F(b)² - F(a)²) / 2)| ≤ ε * ((F(b)² - F(a)²) / 2)`. -/
private lemma integral_F_f_approx (M : Market) {a b L ε : ℝ} {g : ℝ → ℝ}
    (ha : M.a ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hg_cont : ContinuousOn g (Icc a b))
    (hbound : ∀ v ∈ Ioo a b, |g v - L * M.F v| ≤ ε * M.F v) :
    |(∫ v in a..b, g v * M.f v) - L * ((M.F b ^ 2 - M.F a ^ 2) / 2)| ≤
      ε * ((M.F b ^ 2 - M.F a ^ 2) / 2) := by
  have hF_sub := M.F_continuousOn.mono (Icc_subset_Icc ha hb)
  have hf_sub := M.hf_cont.mono (Icc_subset_Icc ha hb)
  have hFf : ∫ v in a..b, M.F v * M.f v = (M.F b ^ 2 - M.F a ^ 2) / 2 := by
    have hF2_cont : ContinuousOn (fun v => M.F v ^ 2 / 2) (Icc a b) := (hF_sub.pow 2).div_const 2
    have hFf_int : IntervalIntegrable (fun v => M.F v * M.f v) volume a b :=
      ((hF_sub.mul hf_sub).mono (by rw [uIcc_of_le hab])).intervalIntegrable
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF2_cont
      (fun v hv => by
        have hd := ((M.hF_deriv_open v ⟨lt_of_le_of_lt ha hv.1, lt_of_lt_of_le hv.2 hb⟩).pow 2).div_const 2
        convert hd using 1; ring)
      hFf_int
    rw [h]; ring
  rw [← hFf, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  have hi_g : IntervalIntegrable (fun v => g v * M.f v) volume a b :=
    ((hg_cont.mul hf_sub).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hi_L : IntervalIntegrable (fun v => L * (M.F v * M.f v)) volume a b :=
    ((continuousOn_const.mul (hF_sub.mul hf_sub)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  have hi_ε : IntervalIntegrable (fun v => ε * (M.F v * M.f v)) volume a b :=
    ((continuousOn_const.mul (hF_sub.mul hf_sub)).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  rw [← intervalIntegral.integral_sub hi_g hi_L]
  have hcont_abs : ContinuousOn (fun v => |g v * M.f v - L * (M.F v * M.f v)|) (Icc a b) :=
    ((hg_cont.mul hf_sub).sub (continuousOn_const.mul (hF_sub.mul hf_sub))).abs
  calc |∫ v in a..b, (g v * M.f v - L * (M.F v * M.f v))|
      ≤ ∫ v in a..b, |g v * M.f v - L * (M.F v * M.f v)| :=
        intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ v in a..b, ε * (M.F v * M.f v) := by
        apply intervalIntegral.integral_mono_ae_restrict hab
          (hcont_abs.mono (by rw [uIcc_of_le hab])).intervalIntegrable hi_ε
        have hne_a : ∀ᵐ (v : ℝ) ∂volume, v ≠ a := by simp [ae_iff, measure_singleton]
        have hne_b : ∀ᵐ (v : ℝ) ∂volume, v ≠ b := by simp [ae_iff, measure_singleton]
        rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne_a, hne_b] with v hva hvb hv
        have hv_oo : v ∈ Ioo a b := ⟨lt_of_le_of_ne hv.1 (Ne.symm hva), lt_of_le_of_ne hv.2 hvb⟩
        have hfv : 0 < M.f v := M.hf_pos v ⟨le_trans ha hv_oo.1.le, le_trans hv_oo.2.le hb⟩
        have hrew : g v * M.f v - L * (M.F v * M.f v) = (g v - L * M.F v) * M.f v := by ring
        rw [hrew, abs_mul, abs_of_pos hfv]
        calc |g v - L * M.F v| * M.f v ≤ (ε * M.F v) * M.f v :=
              mul_le_mul_of_nonneg_right (hbound v hv_oo) hfv.le
          _ = ε * (M.F v * M.f v) := by ring

/-- Small-`v` linearization `v = F(v)/f(0) + o(F(v))` at `M.a = 0`. -/
private lemma v_approx_F_div_f0 (M : Market) (ha0 : M.a = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ v ∈ Ioo (0 : ℝ) (min δ 1), |v - (1 / M.f 0) * M.F v| ≤ η * M.F v := by
  have h0a : M.a ≤ 0 := ha0.le
  have hF0 : M.F 0 = 0 := ha0 ▸ M.hF_a
  have hf0 : 0 < M.f 0 := M.hf_pos 0 ⟨h0a, zero_le_one⟩
  have hcont := Metric.continuousWithinAt_iff.mp (M.hf_cont 0 ⟨h0a, zero_le_one⟩)
  let η' := min (M.f 0 / 2) (η * (M.f 0) ^ 2 / 2)
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  obtain ⟨δ, hδ, hfδ⟩ := hcont η' hη'
  refine ⟨δ, hδ, fun v hv => ?_⟩
  have hv1 : v < 1 := lt_of_lt_of_le hv.2 (min_le_right _ _)
  have hvδ : v < δ := lt_of_lt_of_le hv.2 (min_le_left _ _)
  have hF_mvt : ∃ c ∈ Ioo (0 : ℝ) v, M.F v = M.f c * v := by
    have hcontF : ContinuousOn M.F (Icc 0 v) := M.F_continuousOn.mono (Icc_subset_Icc h0a hv1.le)
    have hdiffF : DifferentiableOn ℝ M.F (Ioo 0 v) := fun x hx =>
      (M.hF_deriv_open x ⟨lt_of_le_of_lt h0a hx.1, lt_trans hx.2 hv1⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope M.F hv.1 hcontF hdiffF
    refine ⟨c, hc, ?_⟩
    rw [(M.hF_deriv_open c ⟨lt_of_le_of_lt h0a hc.1, lt_trans hc.2 hv1⟩).deriv,
      hF0, sub_zero, sub_zero, eq_div_iff hv.1.ne'] at hsl
    exact hsl.symm
  obtain ⟨c, hc, hFv⟩ := hF_mvt
  have hc_mem : c ∈ Icc M.a 1 := ⟨le_trans h0a hc.1.le, le_trans hc.2.le hv1.le⟩
  have hfc_close : |M.f c - M.f 0| < η' := by
    have hdist : dist c 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact lt_trans hc.2 hvδ
    simpa [Real.dist_eq] using hfδ hc_mem hdist
  have hfc_ge : M.f 0 / 2 ≤ M.f c := by
    have h1 : η' ≤ M.f 0 / 2 := min_le_left _ _
    linarith [(abs_lt.mp hfc_close).1]
  have hfc_pos : 0 < M.f c := by linarith
  have hid : v - (1 / M.f 0) * M.F v = ((M.f 0 - M.f c) / (M.f 0 * M.f c)) * M.F v := by
    rw [hFv]; field_simp [hf0.ne', hfc_pos.ne']
  have hFv_nn : 0 ≤ M.F v := (M.F_mem_Icc ⟨le_trans h0a hv.1.le, hv1.le⟩).1
  rw [hid, abs_mul, abs_of_nonneg hFv_nn, abs_div, abs_of_pos (mul_pos hf0 hfc_pos)]
  apply mul_le_mul_of_nonneg_right _ hFv_nn
  rw [div_le_iff₀ (mul_pos hf0 hfc_pos)]
  have hη'2 : η' ≤ η * (M.f 0) ^ 2 / 2 := min_le_right _ _
  have habs : |M.f 0 - M.f c| ≤ η' := by rw [abs_sub_comm]; exact hfc_close.le
  calc |M.f 0 - M.f c| ≤ η' := habs
    _ ≤ η * (M.f 0) ^ 2 / 2 := hη'2
    _ = η * (M.f 0 * (M.f 0 / 2)) := by ring
    _ ≤ η * (M.f 0 * M.f c) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfc_ge hf0.le) hη.le

/-- Limit of Integral 1 in `askingZero_revGain_tendsto_e`. -/
private lemma askingZero_J1_lim (M : Market) (ha0 : M.a = 0) :
    Tendsto (fun e =>
      (∫ v in askingV1 M 0 e..askingV2 M 0 e, v * askingFriv M 0 e v ^ (M.n - 2) * M.f v) / e ^ 2)
      (𝓝[>] 0)
      (nhds (((1 / M.f 0) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)) *
        (((M.m : ℝ) - 1) * ((M.m : ℝ) + 3) / 8))) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hF0 : M.F 0 = 0 := ha0 ▸ M.hF_a
  have hq0 : qRho M 0 = 1 / (M.m : ℝ) := by unfold qRho; rw [hF0, sub_zero]
  have hqpos : 0 < qRho M 0 := qRho_pos M h0a zero_lt_one
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hf0 : 0 < M.f 0 := M.hf_pos 0 ⟨h0a, zero_le_one⟩
  have hA0 : 1 - qRho M 0 = ((M.m : ℝ) - 1) / (M.m : ℝ) := by rw [hq0]; field_simp [hm.ne']
  have hv2_lim := askingV2_tendsto M h0a zero_lt_one
  have hy_div_lim := askingY_div_e_tendsto M h0a zero_lt_one
  let L₁ : ℝ := (1 / M.f 0) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)
  have hFdiff_lim : Tendsto (fun e => ((M.F (askingV2 M 0 e) ^ 2 - M.F (askingV1 M 0 e) ^ 2) / 2) / e ^ 2)
      (𝓝[>] 0) (nhds (((M.m : ℝ) - 1) * ((M.m : ℝ) + 3) / 8)) := by
    have h1 : Tendsto (fun e => ((M.m : ℝ) * (askingY M 0 e / e)) ^ 2 / 2 - 1 / 2)
        (𝓝[>] 0) (nhds (((M.m : ℝ) * (((M.m : ℝ) + 1) / (2 * (M.m : ℝ)))) ^ 2 / 2 - 1 / 2)) :=
      (((hy_div_lim.const_mul (M.m : ℝ)).pow 2).div_const 2).sub tendsto_const_nhds
    have hval : ((M.m : ℝ) * (((M.m : ℝ) + 1) / (2 * (M.m : ℝ)))) ^ 2 / 2 - 1 / 2 =
        ((M.m : ℝ) - 1) * ((M.m : ℝ) + 3) / 8 := by field_simp [hm.ne']; ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
    have hc := asking_coords M h0a zero_lt_one he.1 he.2
    rw [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hF0, zero_add, zero_add]
    field_simp [he.1.ne']
  have hrat_lim : Tendsto (fun e =>
      (∫ v in askingV1 M 0 e..askingV2 M 0 e, v * askingFriv M 0 e v ^ (M.n - 2) * M.f v) /
        ((M.F (askingV2 M 0 e) ^ 2 - M.F (askingV1 M 0 e) ^ 2) / 2))
      (𝓝[>] 0) (nhds L₁) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B_p : ℝ := (1 / M.f 0) + 1
    have hB_p : 0 < B_p := by positivity
    let η₁ := min (ε / 4) 1
    have hη₁ : 0 < η₁ := lt_min (by positivity) zero_lt_one
    obtain ⟨δ₁, hδ₁, hvF⟩ := v_approx_F_div_f0 M ha0 hη₁
    have hpow_cont : ContinuousAt (fun x : ℝ => x ^ (M.n - 2)) (1 - qRho M 0) :=
      (continuous_pow (M.n - 2)).continuousAt
    obtain ⟨δ₂, hδ₂, hpδ⟩ := Metric.continuousAt_iff.mp hpow_cont (ε / (4 * B_p)) (by positivity)
    have hv2_sm : ∀ᶠ e in 𝓝[>] 0, askingV2 M 0 e < min δ₁ 1 :=
      hv2_lim.eventually (Iio_mem_nhds (lt_min hδ₁ zero_lt_one))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hqpos hδ₂), hv2_sm] with e he hv2_s
    have he' : e ∈ Ioo (0 : ℝ) (qRho M 0) := ⟨he.1, lt_of_lt_of_le he.2 (min_le_left _ _)⟩
    have he_δ2 : e < δ₂ := lt_of_lt_of_le he.2 (min_le_right _ _)
    have hc := asking_coords M h0a zero_lt_one he'.1 he'.2
    rcases hc with ⟨_, _, hq0_lt_qr, _, _, h0v1, hv1v2, hv21, hFv1, hFv2, _, hFriv1, _, _, _, _⟩
    have hys := askingY_spec M h0a zero_lt_one he'.1 he'.2
    have hFdiff_pos : 0 < (M.F (askingV2 M 0 e) ^ 2 - M.F (askingV1 M 0 e) ^ 2) / 2 := by
      rw [hFv1, hFv2, hF0, zero_add, zero_add]
      have hmy : e < (M.m : ℝ) * askingY M 0 e := by
        have := (div_lt_iff₀ hm).mp hys.1.1; linarith
      nlinarith [he'.1]
    have hFriv_cont : ContinuousOn (fun v => v * askingFriv M 0 e v ^ (M.n - 2)) (Icc (askingV1 M 0 e) (askingV2 M 0 e)) := by
      have hF := M.F_continuousOn.mono (Icc_subset_Icc (le_trans h0a h0v1.le) hv21.le)
      unfold askingFriv; fun_prop
    have happrox := integral_F_f_approx M (le_trans h0a h0v1.le) hv1v2.le hv21.le
      (L := L₁) (ε := ε / 2) hFriv_cont (fun v hv => by
        have hv_mem : v ∈ Icc M.a 1 := ⟨le_trans h0a (le_trans h0v1.le hv.1.le), le_trans hv.2.le hv21.le⟩
        have hv1_mem : askingV1 M 0 e ∈ Icc M.a 1 := ⟨le_trans h0a h0v1.le, le_trans hv1v2.le hv21.le⟩
        have hv2_mem : askingV2 M 0 e ∈ Icc M.a 1 := ⟨le_trans h0a (lt_trans h0v1 hv1v2).le, hv21.le⟩
        have hvF_b := hvF v ⟨lt_trans h0v1 hv.1, lt_trans hv.2 hv2_s⟩
        have hF_nn : 0 ≤ M.F v := (M.F_mem_Icc hv_mem).1
        have hv_le : v ≤ B_p * M.F v := by
          have h1 := (abs_le.mp hvF_b).2
          have hη_le1 : η₁ ≤ 1 := min_le_right _ _
          dsimp [B_p]; nlinarith [hF_nn]
        have hFriv_close : dist (askingFriv M 0 e v) (1 - qRho M 0) < δ₂ := by
          have hF1 := M.F_strictMonoOn.monotoneOn hv1_mem hv_mem hv.1.le
          have hF2 := M.F_strictMonoOn.monotoneOn hv_mem hv2_mem hv.2.le
          have hlo : 1 - askingQ0 M 0 e ≤ askingFriv M 0 e v := by
            rw [← hFriv1]; unfold askingFriv
            have := div_le_div_of_nonneg_right (by linarith only [hF1] : M.F (askingV2 M 0 e) - M.F v ≤ M.F (askingV2 M 0 e) - M.F (askingV1 M 0 e)) hm1.le
            linarith only [this]
          have hhi : askingFriv M 0 e v ≤ 1 - askingQ1 M 0 e := by
            unfold askingFriv
            have : 0 ≤ (M.F (askingV2 M 0 e) - M.F v) / ((M.m : ℝ) - 1) := div_nonneg (sub_nonneg.mpr hF2) hm1.le
            linarith only [this]
          rw [Real.dist_eq, abs_of_nonneg (by linarith only [hlo, hq0_lt_qr])]
          have hq1_sub : (1 - askingQ1 M 0 e) - (1 - qRho M 0) = askingY M 0 e := by unfold askingQ1; ring
          linarith only [hhi, hq1_sub, hys.1.2, he_δ2]
        have hpow_close : |askingFriv M 0 e v ^ (M.n - 2) - (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)| < ε / (4 * B_p) := by
          have h := hpδ hFriv_close
          rwa [Real.dist_eq, hA0] at h
        have hA_le1 : (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) ≤ 1 :=
          pow_le_one₀ (div_nonneg hm1.le hm.le) (by rw [div_le_one hm]; linarith)
        have hA_nn : 0 ≤ (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) :=
          pow_nonneg (div_nonneg hm1.le hm.le) _
        have hsplit : v * askingFriv M 0 e v ^ (M.n - 2) - L₁ * M.F v =
            v * (askingFriv M 0 e v ^ (M.n - 2) - (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)) +
            (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) * (v - (1 / M.f 0) * M.F v) := by
          dsimp [L₁]; ring
        rw [hsplit]
        have h1 : |v * (askingFriv M 0 e v ^ (M.n - 2) - (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))| ≤
            (ε / 4) * M.F v := by
          rw [abs_mul, abs_of_pos (lt_trans h0v1 hv.1)]
          calc v * |askingFriv M 0 e v ^ (M.n - 2) - (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)|
              ≤ (B_p * M.F v) * (ε / (4 * B_p)) :=
                mul_le_mul hv_le hpow_close.le (abs_nonneg _) (mul_nonneg hB_p.le hF_nn)
            _ = (ε / 4) * M.F v := by field_simp [hB_p.ne']
        have h2 : |(((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) * (v - (1 / M.f 0) * M.F v)| ≤
            (ε / 4) * M.F v := by
          rw [abs_mul, abs_of_nonneg hA_nn]
          calc (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) * |v - (1 / M.f 0) * M.F v|
              ≤ 1 * (η₁ * M.F v) := mul_le_mul hA_le1 hvF_b (abs_nonneg _) zero_le_one
            _ = η₁ * M.F v := one_mul _
            _ ≤ (ε / 4) * M.F v := mul_le_mul_of_nonneg_right (min_le_left _ _) hF_nn
        linarith only [abs_add_le
          (v * (askingFriv M 0 e v ^ (M.n - 2) - (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)))
          ((((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) * (v - (1 / M.f 0) * M.F v)), h1, h2])
    rw [Real.dist_eq]
    set D := (M.F (askingV2 M 0 e) ^ 2 - M.F (askingV1 M 0 e) ^ 2) / 2
    have hid : (∫ v in askingV1 M 0 e..askingV2 M 0 e, v * askingFriv M 0 e v ^ (M.n - 2) * M.f v) / D - L₁ =
        ((∫ v in askingV1 M 0 e..askingV2 M 0 e, v * askingFriv M 0 e v ^ (M.n - 2) * M.f v) - L₁ * D) / D := by
      rw [sub_div, mul_div_cancel_right₀ _ hFdiff_pos.ne']
    rw [hid, abs_div, abs_of_pos hFdiff_pos]
    calc _ ≤ ((ε / 2) * D) / D := div_le_div_of_nonneg_right happrox hFdiff_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hFdiff_pos.ne'
      _ < ε := by linarith
  have hprod := hrat_lim.mul hFdiff_lim
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
  have hc := asking_coords M h0a zero_lt_one he.1 he.2
  have hys := askingY_spec M h0a zero_lt_one he.1 he.2
  have hD_pos : 0 < (M.F (askingV2 M 0 e) ^ 2 - M.F (askingV1 M 0 e) ^ 2) / 2 := by
    rw [hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1, hF0, zero_add, zero_add]
    have hmy : e < (M.m : ℝ) * askingY M 0 e := by
      have := (div_lt_iff₀ hm).mp hys.1.1; linarith
    nlinarith [he.1]
  exact div_mul_div_cancel₀ hD_pos.ne'

private lemma askingZero_J2_lim (M : Market) (ha0 : M.a = 0) :
    Tendsto (fun e =>
      (∫ v in (0 : ℝ)..askingV2 M 0 e, v * (1 - M.A v) * M.A v ^ (M.n - 2) * M.f v) / e ^ 2)
      (𝓝[>] 0)
      (nhds (((1 / M.f 0) * ((1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))) *
        (((M.m : ℝ) + 1) ^ 2 / 8))) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hF0 : M.F 0 = 0 := ha0 ▸ M.hF_a
  have hq0 : qRho M 0 = 1 / (M.m : ℝ) := by unfold qRho; rw [hF0, sub_zero]
  have hqpos : 0 < qRho M 0 := qRho_pos M h0a zero_lt_one
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hf0 : 0 < M.f 0 := M.hf_pos 0 ⟨h0a, zero_le_one⟩
  have hA0 : 1 - qRho M 0 = ((M.m : ℝ) - 1) / (M.m : ℝ) := by rw [hq0]; field_simp [hm.ne']
  have hv2_lim := askingV2_tendsto M h0a zero_lt_one
  have hy_div_lim := askingY_div_e_tendsto M h0a zero_lt_one
  let L₂ : ℝ := (1 / M.f 0) * ((1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))
  have hF2_lim : Tendsto (fun e => ((M.F (askingV2 M 0 e) ^ 2 - M.F 0 ^ 2) / 2) / e ^ 2)
      (𝓝[>] 0) (nhds (((M.m : ℝ) + 1) ^ 2 / 8)) := by
    have h1 : Tendsto (fun e => ((M.m : ℝ) * (askingY M 0 e / e)) ^ 2 / 2)
        (𝓝[>] 0) (nhds (((M.m : ℝ) * (((M.m : ℝ) + 1) / (2 * (M.m : ℝ)))) ^ 2 / 2)) :=
      ((hy_div_lim.const_mul (M.m : ℝ)).pow 2).div_const 2
    have hval : ((M.m : ℝ) * (((M.m : ℝ) + 1) / (2 * (M.m : ℝ)))) ^ 2 / 2 = ((M.m : ℝ) + 1) ^ 2 / 8 := by
      field_simp [hm.ne']; ring
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
    have hc := asking_coords M h0a zero_lt_one he.1 he.2
    rw [hc.2.2.2.2.2.2.2.2.2.1, hF0]
    field_simp [he.1.ne']; ring
  have hrat_lim : Tendsto (fun e =>
      (∫ v in (0 : ℝ)..askingV2 M 0 e, v * (1 - M.A v) * M.A v ^ (M.n - 2) * M.f v) /
        ((M.F (askingV2 M 0 e) ^ 2 - M.F 0 ^ 2) / 2))
      (𝓝[>] 0) (nhds L₂) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B_p : ℝ := (1 / M.f 0) + 1
    have hB_p : 0 < B_p := by positivity
    let η₁ := min (ε / 4) 1
    have hη₁ : 0 < η₁ := lt_min (by positivity) zero_lt_one
    obtain ⟨δ₁, hδ₁, hvF⟩ := v_approx_F_div_f0 M ha0 hη₁
    have hφ_cont : ContinuousAt (fun x : ℝ => (1 - x) * x ^ (M.n - 2)) (1 - qRho M 0) :=
      ((continuous_const.sub continuous_id).mul (continuous_pow (M.n - 2))).continuousAt
    obtain ⟨δ₂, hδ₂, hpδ⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / (4 * B_p)) (by positivity)
    have hv2_sm : ∀ᶠ e in 𝓝[>] 0, askingV2 M 0 e < min δ₁ 1 :=
      hv2_lim.eventually (Iio_mem_nhds (lt_min hδ₁ zero_lt_one))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hqpos hδ₂), hv2_sm] with e he hv2_s
    have he' : e ∈ Ioo (0 : ℝ) (qRho M 0) := ⟨he.1, lt_of_lt_of_le he.2 (min_le_left _ _)⟩
    have he_δ2 : e < δ₂ := lt_of_lt_of_le he.2 (min_le_right _ _)
    have hc := asking_coords M h0a zero_lt_one he'.1 he'.2
    rcases hc with ⟨_, _, _, _, _, h0v1, hv1v2, hv21, _, hFv2, _, _, _, _, _, _⟩
    have hys := askingY_spec M h0a zero_lt_one he'.1 he'.2
    have h0v2 : (0 : ℝ) < askingV2 M 0 e := lt_trans h0v1 hv1v2
    have hF2_pos : 0 < (M.F (askingV2 M 0 e) ^ 2 - M.F 0 ^ 2) / 2 := by
      rw [hFv2, hF0]
      have hy_pos : 0 < askingY M 0 e := lt_trans (div_pos he'.1 hm) hys.1.1
      have hpos : 0 < (M.m : ℝ) * askingY M 0 e := mul_pos hm hy_pos
      have hsq : 0 < (0 + (M.m : ℝ) * askingY M 0 e) ^ 2 - 0 ^ 2 := by
        rw [zero_add, zero_pow two_ne_zero, sub_zero]; exact sq_pos_of_pos hpos
      exact half_pos hsq
    have hg_cont : ContinuousOn (fun v => v * (1 - M.A v) * M.A v ^ (M.n - 2)) (Icc 0 (askingV2 M 0 e)) :=
      (continuousOn_id.mul (continuousOn_const.sub (M.A_continuousOn.mono (Icc_subset_Icc h0a hv21.le)))).mul
        ((M.A_continuousOn.mono (Icc_subset_Icc h0a hv21.le)).pow _)
    have hc_nn : 0 ≤ (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) :=
      mul_nonneg (div_nonneg zero_le_one hm.le) (pow_nonneg (div_nonneg hm1.le hm.le) _)
    have hc_le1 : (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) ≤ 1 := by
      have h1 : 1 / (M.m : ℝ) ≤ 1 := by rw [div_le_one hm]; exact_mod_cast (le_trans (by decide : 1 ≤ 2) M.hm)
      have h2 : (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) ≤ 1 :=
        pow_le_one₀ (div_nonneg hm1.le hm.le) (by rw [div_le_one hm]; linarith only [])
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (pow_nonneg (div_nonneg hm1.le hm.le) _) zero_le_one
        _ = 1 := one_mul 1
    have happrox := integral_F_f_approx M h0a h0v2.le hv21.le (L := L₂) (ε := ε / 2) hg_cont (fun v hv => by
      have hv_mem : v ∈ Icc M.a 1 := ⟨le_trans h0a hv.1.le, le_trans hv.2.le hv21.le⟩
      have hvF_b := hvF v ⟨hv.1, lt_trans hv.2 hv2_s⟩
      have hF_nn : 0 ≤ M.F v := (M.F_mem_Icc hv_mem).1
      have hv_le : v ≤ B_p * M.F v := by
        have h1 := (abs_le.mp hvF_b).2
        have hη_le1 : η₁ * M.F v ≤ 1 * M.F v := mul_le_mul_of_nonneg_right (min_le_right _ _) hF_nn
        dsimp [B_p]; linarith only [h1, hη_le1]
      have hA_close : dist (M.A v) (1 - qRho M 0) < δ₂ := by
        have hF2 := M.F_strictMonoOn.monotoneOn hv_mem ⟨le_trans h0a h0v2.le, hv21.le⟩ hv.2.le
        have hsub : M.A v - (1 - qRho M 0) = M.F v / (M.m : ℝ) := by
          unfold Market.A; rw [hq0]; ring
        rw [Real.dist_eq, hsub, abs_of_nonneg (div_nonneg hF_nn hm.le), div_lt_iff₀ hm]
        rw [hFv2, hF0, zero_add] at hF2
        have hmul : (M.m : ℝ) * askingY M 0 e < δ₂ * (M.m : ℝ) := by
          rw [mul_comm δ₂]; exact mul_lt_mul_of_pos_left (lt_trans hys.1.2 he_δ2) hm
        exact lt_of_le_of_lt hF2 hmul
      have hφ_close : |(1 - M.A v) * M.A v ^ (M.n - 2) -
          (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)| < ε / (4 * B_p) := by
        have h := hpδ hA_close
        rw [Real.dist_eq, show 1 - (1 - qRho M 0) = 1 / (M.m : ℝ) by rw [hq0]; ring, hA0] at h
        exact h
      have hsplit : v * (1 - M.A v) * M.A v ^ (M.n - 2) - L₂ * M.F v =
          v * ((1 - M.A v) * M.A v ^ (M.n - 2) - (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)) +
          ((1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)) * (v - (1 / M.f 0) * M.F v) := by
        dsimp [L₂]; ring
      rw [hsplit]
      have h1 : |v * ((1 - M.A v) * M.A v ^ (M.n - 2) -
            (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))| ≤ (ε / 4) * M.F v := by
        rw [abs_mul, abs_of_pos hv.1]
        calc v * |(1 - M.A v) * M.A v ^ (M.n - 2) -
                (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)|
            ≤ (B_p * M.F v) * (ε / (4 * B_p)) :=
              mul_le_mul hv_le hφ_close.le (abs_nonneg _) (mul_nonneg hB_p.le hF_nn)
          _ = (ε / 4) * M.F v := by
              rw [show (B_p * M.F v) * (ε / (4 * B_p)) = (B_p / B_p) * ((ε / 4) * M.F v) by ring,
                div_self hB_p.ne', one_mul]
      have h2 : |((1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)) * (v - (1 / M.f 0) * M.F v)| ≤
          (ε / 4) * M.F v := by
        rw [abs_mul, abs_of_nonneg hc_nn]
        calc _ ≤ 1 * (η₁ * M.F v) := mul_le_mul hc_le1 hvF_b (abs_nonneg _) zero_le_one
          _ = η₁ * M.F v := one_mul _
          _ ≤ (ε / 4) * M.F v := mul_le_mul_of_nonneg_right (min_le_left _ _) hF_nn
      linarith only [abs_add_le
        (v * ((1 - M.A v) * M.A v ^ (M.n - 2) - (1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)))
        (((1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)) * (v - (1 / M.f 0) * M.F v)), h1, h2])
    rw [Real.dist_eq]
    set D := (M.F (askingV2 M 0 e) ^ 2 - M.F 0 ^ 2) / 2
    have hid : (∫ v in (0 : ℝ)..askingV2 M 0 e, v * (1 - M.A v) * M.A v ^ (M.n - 2) * M.f v) / D - L₂ =
        ((∫ v in (0 : ℝ)..askingV2 M 0 e, v * (1 - M.A v) * M.A v ^ (M.n - 2) * M.f v) - L₂ * D) / D := by
      rw [sub_div, mul_div_cancel_right₀ _ hF2_pos.ne']
    rw [hid, abs_div, abs_of_pos hF2_pos]
    calc _ ≤ ((ε / 2) * D) / D := div_le_div_of_nonneg_right happrox hF2_pos.le
      _ = ε / 2 := mul_div_cancel_right₀ _ hF2_pos.ne'
      _ < ε := half_lt_self hε
  have hprod := hrat_lim.mul hF2_lim
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
  have hc := asking_coords M h0a zero_lt_one he.1 he.2
  have hys := askingY_spec M h0a zero_lt_one he.1 he.2
  have hD_pos : 0 < (M.F (askingV2 M 0 e) ^ 2 - M.F 0 ^ 2) / 2 := by
    rw [hc.2.2.2.2.2.2.2.2.2.1, hF0]
    have hy_pos : 0 < askingY M 0 e := lt_trans (div_pos he.1 hm) hys.1.1
    have hpos : 0 < (M.m : ℝ) * askingY M 0 e := mul_pos hm hy_pos
    have hsq : 0 < (0 + (M.m : ℝ) * askingY M 0 e) ^ 2 - 0 ^ 2 := by
      rw [zero_add, zero_pow two_ne_zero, sub_zero]; exact sq_pos_of_pos hpos
    exact half_pos hsq
  exact div_mul_div_cancel₀ hD_pos.ne'

/-- Quadratic limit of asking-price revenue gain in `e` at `M.a = ρ = 0`:
`(R_dev(e) - R_sym) / e² → (n(n-1)(m-1) / (8 m² f(0))) * ((m-1)/m)^(n-2)`. -/
private lemma askingZero_revGain_tendsto_e (M : Market) (ha0 : M.a = 0) :
    Tendsto (fun e =>
      (if h : 0 < e ∧ e < qRho M 0 then
        have hc := asking_coords M ha0.le zero_lt_one h.1 h.2
        sellerRev M (askingMech 0 (askingBeta M 0 e) le_rfl
          (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le))
          (askingVisit M 0 e) (seller0 M) -
        sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M)
      else 0) / e ^ 2)
      (𝓝[>] 0)
      (nhds (((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (8 * (M.m : ℝ) ^ 2 * M.f 0)) *
        (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))) := by
  have h0a : M.a ≤ 0 := ha0.le
  have hF0 : M.F 0 = 0 := ha0 ▸ M.hF_a
  have hq0 : qRho M 0 = 1 / (M.m : ℝ) := by unfold qRho; rw [hF0, sub_zero]
  have hqpos : 0 < qRho M 0 := qRho_pos M h0a zero_lt_one
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hf0 : 0 < M.f 0 := M.hf_pos 0 ⟨h0a, zero_le_one⟩
  have hy_div_lim := askingY_div_e_tendsto M h0a zero_lt_one
  let L₁ : ℝ := (1 / M.f 0) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2)
  let L₂ : ℝ := (1 / M.f 0) * ((1 / (M.m : ℝ)) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))
  have hJ1_lim := askingZero_J1_lim M ha0
  have hJ2_lim := askingZero_J2_lim M ha0
  have hq1_lim : Tendsto (askingQ1 M 0) (𝓝[>] 0) (nhds (1 / (M.m : ℝ))) := by
    have hy0 : Tendsto (askingY M 0) (𝓝[>] 0) (nhds 0) := by
      have h := (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hy_div_lim
      rw [zero_mul] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      exact mul_div_cancel₀ _ (ne_of_gt (mem_Ioi.mp he))
    have h := (tendsto_const_nhds (x := qRho M 0)).sub hy0
    have h' : Tendsto (askingQ1 M 0) (𝓝[>] 0) (nhds (qRho M 0 - 0)) := h
    rwa [hq0, sub_zero] at h'
  have hT1 := ((hq1_lim.const_mul ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1))).mul hJ1_lim)
  have hT2 := hJ2_lim.const_mul ((M.n : ℝ) * ((M.n : ℝ) - 1) / (M.m : ℝ))
  have hdiff := hT1.sub hT2
  have hlim_eq : ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) * (1 / (M.m : ℝ)) *
        (L₁ * (((M.m : ℝ) - 1) * ((M.m : ℝ) + 3) / 8)) -
      ((M.n : ℝ) * ((M.n : ℝ) - 1) / (M.m : ℝ)) * (L₂ * (((M.m : ℝ) + 1) ^ 2 / 8)) =
      ((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (8 * (M.m : ℝ) ^ 2 * M.f 0)) *
        (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) := by
    dsimp [L₁, L₂]; field_simp [hm.ne', hm1.ne', hf0.ne']; ring
  rw [hlim_eq] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hqpos] with e he
  simp only [he.1, he.2, and_self, ↓reduceDIte]
  have hc := asking_coords M h0a zero_lt_one he.1 he.2
  rw [askingZero_revGain_eq M ha0 he.1 he.2
    (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le)]
  have h1 : (∫ v in askingV1 M 0 e..askingV2 M 0 e,
      v * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1))) =
      (∫ v in askingV1 M 0 e..askingV2 M 0 e, v * askingFriv M 0 e v ^ (M.n - 2) * M.f v) / ((M.m : ℝ) - 1) := by
    rw [← intervalIntegral.integral_div]; congr 1; ext v; ring
  have h2 : (∫ v in (0 : ℝ)..askingV2 M 0 e,
      v * (1 - M.A v) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ))) =
      (∫ v in (0 : ℝ)..askingV2 M 0 e, v * (1 - M.A v) * M.A v ^ (M.n - 2) * M.f v) / (M.m : ℝ) := by
    rw [← intervalIntegral.integral_div]; congr 1; ext v; ring
  rw [h1, h2]; ring

/-- **Item 4a (Main Result — Virág (2007) No-Withholding Second-Order Failure at `a = 0`)**:
Suppose `M.a = 0` (`m ≥ 2, n ≥ 2`). Against `SPA(0)^{m-1}`:
- For every `y ∈ (0, 1 / m²)`, there is a unique pooled mass `e(y) = askingZeroE M y ∈ (y, m y) ⊂ (0, 1/m)`
  with `askingY M 0 (e y) = y`, rival upper-tail traffic `q₁ = 1/m - y`, asking price
  `β(y) = askingBeta M 0 (e y) ∈ (0, 1)`, and `IsSR` continuation `askingVisit M 0 (e y)`.
- Its revenue gain over symmetric `SPA(0)^m` satisfies
  `(R_dev(y) - R_sym) / y² → (n(n-1)(m-1) / (2(m+1)² f(0))) * ((m-1)/m)^(n-2) > 0` as `y → 0⁺`.
- Consequently, for all sufficiently small `y > 0`, `(0, {(0, β(y))})` strictly raises seller 0's
  `sellerRev` over symmetric `SPA(0)^m`. -/
theorem prop_nowithhold_a0 (M : Market) (ha0 : M.a = 0) :
    (∀ y ∈ Ioo (0 : ℝ) (1 / ((M.m : ℝ) ^ 2)),
      askingZeroE M y ∈ Ioo (0 : ℝ) (qRho M 0) ∧
      ∃ (h0β : 0 < askingBeta M 0 (askingZeroE M y))
        (hβ1 : askingBeta M 0 (askingZeroE M y) ≤ 1),
        askingY M 0 (askingZeroE M y) = y ∧
        askingQ1 M 0 (askingZeroE M y) = 1 / (M.m : ℝ) - y ∧
        IsSR M (askingProfile M 0 (askingBeta M 0 (askingZeroE M y)) le_rfl h0β hβ1)
          (askingVisit M 0 (askingZeroE M y))) ∧
    Tendsto (fun y =>
      (if h : 0 < y ∧ y < 1 / ((M.m : ℝ) ^ 2) then
        have he := (askingZeroE_eq_askingY M ha0 h.1 h.2).1
        have hc := asking_coords M ha0.le zero_lt_one he.1 he.2
        sellerRev M (askingMech 0 (askingBeta M 0 (askingZeroE M y)) le_rfl
          (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le))
          (askingVisit M 0 (askingZeroE M y)) (seller0 M) -
        sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M)
      else 0) / y ^ 2)
      (𝓝[>] 0)
      (nhds (((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (2 * ((M.m : ℝ) + 1) ^ 2 * M.f 0)) *
        (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))) ∧
    ∀ᶠ y in 𝓝[>] 0,
      ∃ (h0β : 0 < askingBeta M 0 (askingZeroE M y)) (hβ1 : askingBeta M 0 (askingZeroE M y) ≤ 1),
        IsSR M (askingProfile M 0 (askingBeta M 0 (askingZeroE M y)) le_rfl h0β hβ1)
          (askingVisit M 0 (askingZeroE M y)) ∧
        sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M) <
          sellerRev M (askingMech 0 (askingBeta M 0 (askingZeroE M y)) le_rfl h0β hβ1)
            (askingVisit M 0 (askingZeroE M y)) (seller0 M) := by
  have hm := M.m_pos_real
  have hm1 := M.m_sub_one_pos_real
  have hn := M.n_pos_real
  have hn1 := M.n_sub_one_pos_real
  have hf0 : 0 < M.f 0 := M.hf_pos 0 ⟨ha0.le, zero_le_one⟩
  have hq0 : qRho M 0 = 1 / (M.m : ℝ) := by unfold qRho; rw [← ha0, M.hF_a, sub_zero]
  have hm2_pos : (0 : ℝ) < 1 / ((M.m : ℝ) ^ 2) := by positivity
  have h_ex : ∀ y ∈ Ioo (0 : ℝ) (1 / ((M.m : ℝ) ^ 2)),
      askingZeroE M y ∈ Ioo (0 : ℝ) (qRho M 0) ∧
      ∃ (h0β : 0 < askingBeta M 0 (askingZeroE M y))
        (hβ1 : askingBeta M 0 (askingZeroE M y) ≤ 1),
        askingY M 0 (askingZeroE M y) = y ∧
        askingQ1 M 0 (askingZeroE M y) = 1 / (M.m : ℝ) - y ∧
        IsSR M (askingProfile M 0 (askingBeta M 0 (askingZeroE M y)) le_rfl h0β hβ1)
          (askingVisit M 0 (askingZeroE M y)) := by
    intro y hy
    obtain ⟨he, hy_eq⟩ := askingZeroE_eq_askingY M ha0 hy.1 hy.2
    have hc := asking_coords M ha0.le zero_lt_one he.1 he.2
    have h0β : 0 < askingBeta M 0 (askingZeroE M y) := lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hβ1 : askingBeta M 0 (askingZeroE M y) ≤ 1 :=
      le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le
    refine ⟨he, h0β, hβ1, hy_eq, ?_, askingZero_sr M ha0 he.1 he.2 h0β hβ1⟩
    unfold askingQ1; rw [hq0, hy_eq]
  have he_tend0 : Tendsto (askingZeroE M) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hmy : Tendsto (fun y : ℝ => (M.m : ℝ) * y) (𝓝[>] 0) (nhds 0) := by
        have hid : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (nhds 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa [mul_zero] using hid.const_mul (M.m : ℝ)
      refine squeeze_zero' ?_ ?_ hmy
      · filter_upwards [Ioo_mem_nhdsGT hm2_pos] with y hy
        exact (askingZeroE_eq_askingY M ha0 hy.1 hy.2).1.1.le
      · filter_upwards [Ioo_mem_nhdsGT hm2_pos] with y hy
        have hmR : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
        have hym : y < 1 / (M.m : ℝ) := lt_trans hy.2 (one_div_lt_one_div_of_lt hm (by nlinarith))
        exact (askingZeroE_spec M ha0 hy.1 hym).1.2.le
    · filter_upwards [Ioo_mem_nhdsGT hm2_pos] with y hy
      exact (askingZeroE_eq_askingY M ha0 hy.1 hy.2).1.1
  have he_div_y : Tendsto (fun y => askingZeroE M y / y) (𝓝[>] 0) (nhds (2 * (M.m : ℝ) / ((M.m : ℝ) + 1))) := by
    have hy_div_e : Tendsto (fun y => y / askingZeroE M y) (𝓝[>] 0) (nhds (((M.m : ℝ) + 1) / (2 * (M.m : ℝ)))) := by
      have h := (askingY_div_e_tendsto M ha0.le zero_lt_one).comp he_tend0
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hm2_pos] with y hy
      dsimp [Function.comp]
      rw [(askingZeroE_eq_askingY M ha0 hy.1 hy.2).2]
    have hinv := hy_div_e.inv₀ (by positivity)
    rw [inv_div] at hinv
    refine hinv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm2_pos] with y _
    rw [inv_div]
  have hgain_e := (askingZero_revGain_tendsto_e M ha0).comp he_tend0
  have hgain_y : Tendsto (fun y =>
      (if h : 0 < y ∧ y < 1 / ((M.m : ℝ) ^ 2) then
        have he := (askingZeroE_eq_askingY M ha0 h.1 h.2).1
        have hc := asking_coords M ha0.le zero_lt_one he.1 he.2
        sellerRev M (askingMech 0 (askingBeta M 0 (askingZeroE M y)) le_rfl
          (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
          (le_trans hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.le hc.2.2.2.2.2.2.2.1.le))
          (askingVisit M 0 (askingZeroE M y)) (seller0 M) -
        sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M)
      else 0) / y ^ 2)
      (𝓝[>] 0)
      (nhds (((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (2 * ((M.m : ℝ) + 1) ^ 2 * M.f 0)) *
        (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2))) := by
    have hprod := hgain_e.mul (he_div_y.pow 2)
    have hval : ((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (8 * (M.m : ℝ) ^ 2 * M.f 0)) *
          (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) * (2 * (M.m : ℝ) / ((M.m : ℝ) + 1)) ^ 2 =
        ((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (2 * ((M.m : ℝ) + 1) ^ 2 * M.f 0)) *
          (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) := by
      have hm1p : (M.m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm.ne', hf0.ne', hm1p]; ring
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hm2_pos] with y hy
    have he := (askingZeroE_eq_askingY M ha0 hy.1 hy.2).1
    dsimp [Function.comp]
    simp only [hy.1, hy.2, he.1, he.2, and_self, ↓reduceDIte]
    field_simp [he.1.ne', hy.1.ne']
  have hlim_pos : 0 < ((M.n : ℝ) * ((M.n : ℝ) - 1) * ((M.m : ℝ) - 1) / (2 * ((M.m : ℝ) + 1) ^ 2 * M.f 0)) *
      (((M.m : ℝ) - 1) / (M.m : ℝ)) ^ (M.n - 2) := by positivity
  refine ⟨h_ex, hgain_y, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hm2_pos, hgain_y.eventually (Ioi_mem_nhds hlim_pos)] with y hy hpos
  obtain ⟨he, h0β, hβ1, _, _, hSR⟩ := h_ex y hy
  simp only [hy.1, hy.2, and_self, ↓reduceDIte] at hpos
  have hdiff := (div_pos_iff_of_pos_right (sq_pos_of_pos hy.1)).mp hpos
  exact ⟨h0β, hβ1, hSR, sub_pos.mp hdiff⟩

/-- The benchmark uniform market `U[0, 1]` with `m = 2` sellers and `n = 2` buyers. -/
noncomputable def unif01Market : Market where
  m := 2
  n := 2
  hm := le_rfl
  hn := le_rfl
  a := 0
  ha0 := le_rfl
  ha1 := zero_lt_one
  F := fun v => max 0 v
  f := fun v => if v < 0 then 0 else 1
  hF_a := max_self 0
  hF_1 := max_eq_right zero_le_one
  hF_below := fun _ hv => max_eq_left hv
  hf_below := fun _ hv => ite_eq_left_iff.mpr fun h => absurd hv h
  hf_cont := continuousOn_const.congr fun v hv => ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv.1)
  hf_pos := fun v hv => by simp [not_lt.mpr hv.1]
  hF_deriv_within := fun v hv => by
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv.1)]
    exact (hasDerivAt_id v).hasDerivWithinAt.congr (fun x hx => max_eq_right hx.1) (max_eq_right hv.1)
  hF_deriv_open := fun v hv => by
    rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv.1.le)]
    exact (hasDerivAt_id v).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hv.1] with x hx; exact max_eq_right (le_of_lt hx))

/-- **Exact Closed-Form `U[0, 1], m = n = 2` Asking-Price Revenue Formula (Proposition `prop:nowithhold`)**:
For every `y ∈ (0, 1/8)` (with `e = 4y/3` and asking price `β = 5y/3`), the asking-price
deviation `(0, {(0, 5y/3)})` induces the `IsSR` continuation `askingVisit unif01Market 0 (4y/3)`
and yields exact seller-0 revenue
`R₁ = 1/12 + (y² / 9) * (1 - 8 * y) > 1/12 = R*(0)`! -/
theorem prop_nowithhold_unif_m2n2 {y : ℝ} (hy0 : 0 < y) (hy8 : y < 1 / 8) :
    let M := unif01Market
    let e := 4 * y / 3
    let β := 5 * y / 3
    have h0β : 0 < β := by dsimp [β]; linarith
    have hβ1 : β ≤ 1 := by dsimp [β]; linarith
    askingY M 0 e = y ∧
    askingBeta M 0 e = β ∧
    IsSR M (askingProfile M 0 β le_rfl h0β hβ1) (askingVisit M 0 e) ∧
    sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M) = 1 / 12 ∧
    sellerRev M (askingMech 0 β le_rfl h0β hβ1) (askingVisit M 0 e) (seller0 M) =
      1 / 12 + (y ^ 2 / 9) * (1 - 8 * y) ∧
    1 / 12 < sellerRev M (askingMech 0 β le_rfl h0β hβ1) (askingVisit M 0 e) (seller0 M) := by
  intro M e β h0β hβ1
  have hq0 : qRho M 0 = 1 / 2 := by unfold qRho; change ((1 : ℝ) - max 0 0) / ((2 : ℕ) : ℝ) = 1 / 2; norm_num
  have he0 : 0 < e := by dsimp [e]; linarith
  have heq : e < qRho M 0 := by rw [hq0]; dsimp [e]; linarith
  have hphi0 : askingPhi M 0 e y = 0 := by
    unfold askingPhi; rw [hq0]
    have hne : 1 - (1 / 2 - y + e) ≠ 1 - (1 / 2 - y) := by dsimp [e]; linarith
    unfold poolAvg; simp only [hne, ↓reduceIte]
    change (1 - (1 / 2 + (y - e) / ((2 : ℕ) - 1))) ^ (2 - 1) -
      ((1 - (1 / 2 - y)) ^ 2 - (1 - (1 / 2 - y + e)) ^ 2) / ((2 : ℕ) * ((1 - (1 / 2 - y)) - (1 - (1 / 2 - y + e)))) = 0
    have hsub : (1 - (1 / 2 - y)) - (1 - (1 / 2 - y + e)) = e := by ring
    rw [hsub]; dsimp [e]; field_simp [hy0.ne']; ring
  have hy_eq : askingY M 0 e = y := by
    have hy_oo : y ∈ Ioo (e / (M.m : ℝ)) e := by
      change y ∈ Ioo (e / (2 : ℕ)) e; dsimp [e]; constructor <;> linarith
    exact (exists_unique_askingY M le_rfl zero_lt_one he0 heq).unique
      (askingY_spec M le_rfl zero_lt_one he0 heq) ⟨hy_oo, hphi0⟩
  have hinvF : ∀ u ∈ Icc (0 : ℝ) 1, M.invF u = u := fun u hu => by
    have hmem := M.invF_mem hu.1 hu.2
    have hFu := M.F_invF hu.1 hu.2
    have hF : M.F (M.invF u) = M.invF u := max_eq_right hmem.1
    linarith [hFu]
  have hv1_eq : askingV1 M 0 e = 4 * y / 3 := by
    unfold askingV1; rw [show M.F 0 = 0 from max_self 0, zero_add]
    exact hinvF e ⟨he0.le, by dsimp [e]; linarith⟩
  have hv2_eq : askingV2 M 0 e = 2 * y := by
    unfold askingV2; rw [show M.F 0 = 0 from max_self 0, zero_add, hy_eq]
    have hmy : (M.m : ℝ) * y = 2 * y := by change (2 : ℕ) * y = 2 * y; norm_num
    rw [hmy]; exact hinvF (2 * y) ⟨by linarith, by linarith⟩
  have hq1_eq : askingQ1 M 0 e = 1 / 2 - y := by unfold askingQ1; rw [hq0, hy_eq]
  have hq0_eq : askingQ0 M 0 e = 1 / 2 - y / 3 := by
    unfold askingQ0; rw [hq0, hy_eq]; change 1 / 2 + (y - 4 * y / 3) / ((2 : ℕ) - 1) = 1 / 2 - y / 3; norm_num; ring
  have hbarx_eq : askingBarX M 0 e = 1 / 2 + y / 3 := by
    unfold askingBarX; rw [hq0_eq]; change (1 - (1 / 2 - y / 3)) ^ (2 - 1) = 1 / 2 + y / 3; norm_num; ring
  have hFriv_eq : ∀ v ∈ Icc (4 * y / 3) (2 * y), askingFriv M 0 e v = 1 / 2 - y + v := by
    intro v hv; unfold askingFriv; rw [hq1_eq, hv2_eq]
    have hFv : M.F v = v := max_eq_right (by linarith [hv.1])
    have hF2 : M.F (2 * y) = 2 * y := max_eq_right (by linarith)
    rw [hFv, hF2]; change 1 - (1 / 2 - y) - (2 * y - v) / ((2 : ℕ) - 1) = 1 / 2 - y + v; norm_num; ring
  have hβ_eq : askingBeta M 0 e = β := by
    unfold askingBeta; rw [hv1_eq, hv2_eq, hq1_eq, hbarx_eq]
    have hint : ∫ v in (4 * y / 3)..(2 * y), (askingFriv M 0 e v ^ (M.n - 1) - (1 / 2 + y / 3)) = 2 * y ^ 2 / 9 := by
      have hcongr : ∫ v in (4 * y / 3)..(2 * y), (askingFriv M 0 e v ^ (M.n - 1) - (1 / 2 + y / 3)) =
          ∫ v in (4 * y / 3)..(2 * y), (v - 4 * y / 3) := by
        apply intervalIntegral.integral_congr; intro v hv
        rw [uIcc_of_le (by linarith : 4 * y / 3 ≤ 2 * y)] at hv
        change askingFriv M 0 e v ^ (2 - 1) - (1 / 2 + y / 3) = v - 4 * y / 3
        rw [hFriv_eq v hv]; ring
      have hid_int : IntervalIntegrable (fun v : ℝ => v) volume (4 * y / 3) (2 * y) :=
        continuous_id.intervalIntegrable _ _
      rw [hcongr, intervalIntegral.integral_sub hid_int intervalIntegrable_const,
        integral_id, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hint]; change 2 * y - 2 * y ^ 2 / 9 / ((1 - (1 / 2 - y)) ^ (2 - 1) - (1 / 2 + y / 3)) = 5 * y / 3
    have hden : (1 - (1 / 2 - y)) ^ (2 - 1) - (1 / 2 + y / 3) = 2 * y / 3 := by ring
    rw [hden]; field_simp [hy0.ne']; ring
  have hSR_e := askingZero_sr M rfl he0 heq (by rw [hβ_eq]; exact h0β) (by rw [hβ_eq]; exact hβ1)
  have hprof_eq := askingProfile_eq_of_eq M hβ_eq le_rfl (by rw [hβ_eq]; exact h0β) (by rw [hβ_eq]; exact hβ1) h0β hβ1
  rw [hprof_eq] at hSR_e
  have hR_sym : sellerRev M (SPA 0 le_rfl zero_le_one) (unifVisit M) (seller0 M) = 1 / 12 := by
    have hA_eq : ∀ v ∈ Icc (0 : ℝ) 1, M.A v = (1 + v) / 2 := fun v hv => by
      unfold Market.A; change 1 - (1 - max 0 v) / (2 : ℕ) = (1 + v) / 2; rw [max_eq_right hv.1]; norm_num; ring
    have hs_eq : ∀ v ∈ Icc (0 : ℝ) 1, surplus M (SPA 0 le_rfl zero_le_one) (effDist M (unifVisit M) (seller0 M)) v =
        v / 2 + v ^ 2 / 4 := by
      intro v hv
      rw [surplus_SPA_unif M le_rfl zero_le_one le_rfl (seller0 M) hv.1 hv.2]
      rcases eq_or_lt_of_le hv.1 with rfl | hpos
      · simp
      · simp only [not_le.mpr hpos, ↓reduceIte]
        have hc : ∫ u in (0 : ℝ)..v, M.A u ^ (M.n - 1) = ∫ u in (0 : ℝ)..v, (1 / 2 + u / 2) := by
          apply intervalIntegral.integral_congr; intro u hu; rw [uIcc_of_le hv.1] at hu
          change M.A u ^ (2 - 1) = 1 / 2 + u / 2; rw [hA_eq u ⟨hu.1, le_trans hu.2 hv.2⟩]; ring
        have hdiv_int : IntervalIntegrable (fun u : ℝ => u / 2) volume 0 v :=
          (continuous_id.div_const 2).intervalIntegrable _ _
        rw [hc, intervalIntegral.integral_add intervalIntegrable_const hdiv_int,
          intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
        ring
    unfold sellerRev
    change ((2 : ℕ) : ℝ) * ∫ v in (0 : ℝ)..1,
      payment M (SPA 0 le_rfl zero_le_one) (effDist M (unifVisit M) (seller0 M)) v *
      (unifVisit M).θ (seller0 M) v * M.f v = 1 / 12
    have hcongr : ∀ v ∈ Ioo (0 : ℝ) 1,
        payment M (SPA 0 le_rfl zero_le_one) (effDist M (unifVisit M) (seller0 M)) v *
        (unifVisit M).θ (seller0 M) v * M.f v = v ^ 2 / 8 := by
      intro v hv; unfold payment
      rw [alloc_SPA_unif M le_rfl zero_le_one le_rfl (seller0 M) hv.2.le,
        hs_eq v (Ioo_subset_Icc_self hv)]
      simp only [not_lt.mpr hv.1.le, ↓reduceIte]
      have hAv : M.A v ^ (M.n - 1) = (1 + v) / 2 := by
        change M.A v ^ (2 - 1) = (1 + v) / 2; rw [hA_eq v (Ioo_subset_Icc_self hv)]; ring
      have hθ : (unifVisit M).θ (seller0 M) v = 1 / 2 := by dsimp [unifVisit]; change (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2; norm_num
      have hf : M.f v = 1 := ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv.1.le)
      rw [hAv, hθ, hf]; ring
    rw [intervalIntegral_congr_Ioo zero_le_one hcongr, intervalIntegral.integral_div, integral_pow]
    norm_num
  have hgain := askingZero_revGain_eq M rfl he0 heq (by rw [hβ_eq]; exact h0β) (by rw [hβ_eq]; exact hβ1)
  have hmech_eq : askingMech 0 (askingBeta M 0 e) le_rfl (by rw [hβ_eq]; exact h0β) (by rw [hβ_eq]; exact hβ1) =
      askingMech 0 β le_rfl h0β hβ1 := by
    have := congrFun hprof_eq (seller0 M); simpa [askingProfile] using this
  rw [hmech_eq, hR_sym, hq1_eq, hv1_eq, hv2_eq] at hgain
  have hI1 : ∫ v in (4 * y / 3)..(2 * y),
      v * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1)) = 10 * y ^ 2 / 9 := by
    have hcongr : ∫ v in (4 * y / 3)..(2 * y),
        v * askingFriv M 0 e v ^ (M.n - 2) * (M.f v / ((M.m : ℝ) - 1)) = ∫ v in (4 * y / 3)..(2 * y), v := by
      apply intervalIntegral.integral_congr; intro v hv
      rw [uIcc_of_le (by linarith : 4 * y / 3 ≤ 2 * y)] at hv
      have hf : M.f v = 1 := ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (by linarith [hv.1]))
      change v * askingFriv M 0 e v ^ (2 - 2) * (M.f v / ((2 : ℕ) - 1)) = v
      rw [hf]; norm_num
    rw [hcongr, integral_id]; ring
  have hI2 : ∫ v in (0 : ℝ)..(2 * y),
      v * (1 - M.A v) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ)) = y ^ 2 / 2 - 2 * y ^ 3 / 3 := by
    have hcongr : ∫ v in (0 : ℝ)..(2 * y),
        v * (1 - M.A v) * M.A v ^ (M.n - 2) * (M.f v / (M.m : ℝ)) =
        ∫ v in (0 : ℝ)..(2 * y), (v / 4 - v ^ 2 / 4) := by
      apply intervalIntegral.integral_congr; intro v hv
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 * y)] at hv
      have hAv : M.A v = (1 + v) / 2 := by
        unfold Market.A; change 1 - (1 - max 0 v) / (2 : ℕ) = (1 + v) / 2; rw [max_eq_right hv.1]; norm_num; ring
      have hf : M.f v = 1 := ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hv.1)
      change v * (1 - M.A v) * M.A v ^ (2 - 2) * (M.f v / (2 : ℕ)) = v / 4 - v ^ 2 / 4
      rw [hAv, hf]; norm_num; ring
    have hi1 : IntervalIntegrable (fun v : ℝ => v / 4) volume 0 (2 * y) :=
      (continuous_id.div_const 4).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun v : ℝ => v ^ 2 / 4) volume 0 (2 * y) :=
      ((continuous_pow 2).div_const 4).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_div, intervalIntegral.integral_div, integral_id, integral_pow]
    ring
  rw [hI1, hI2] at hgain
  have hrev_val : sellerRev M (askingMech 0 β le_rfl h0β hβ1) (askingVisit M 0 e) (seller0 M) =
      1 / 12 + (y ^ 2 / 9) * (1 - 8 * y) := by
    change sellerRev M (askingMech 0 β le_rfl h0β hβ1) (askingVisit M 0 e) (seller0 M) - 1 / 12 =
      ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * (1 / 2 - y) * (10 * y ^ 2 / 9) -
      ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) * (y ^ 2 / 2 - 2 * y ^ 3 / 3) at hgain
    norm_num at hgain; linarith
  refine ⟨hy_eq, hβ_eq, hSR_e, hR_sym, hrev_val, ?_⟩
  rw [hrev_val]
  have hpos : 0 < (y ^ 2 / 9) * (1 - 8 * y) := mul_pos (div_pos (sq_pos_of_pos hy0) (by norm_num)) (by linarith)
  linarith

/-- **Item 4a Contrast (Covered-Market Robustness at `ρ = 0`)**:
When `0 < M.a`, `M.psi` is nondecreasing on `[M.a, 1]`, and `0 ≤ M.psi M.a`, for EVERY
no-withholding deviation `mech` (`mech.r = 0`) and EVERY `IsSR` continuation `θ` against
`SPA(0)^{m-1}`, seller 0's expected revenue is at most the symmetric `SPA(0)^m` revenue. -/
theorem prop_nowithhold_covered_contrast (M : Market) (ha : 0 < M.a)
    (hpsi_mono : MonotoneOn M.psi (Icc M.a 1))
    (hpsi_a : 0 ≤ M.psi M.a)
    (mech : HierarchicalMech) (hr0 : mech.r = 0) (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech 0 le_rfl zero_le_one) θ) :
    sellerRev M mech θ 0 ≤ sellerRev M (SPA 0 le_rfl zero_le_one) (uniformVisit M) 0 := by
  obtain ⟨P⟩ := M.exists_inverseDemand
  let C := unilateralContinuation_of_isSR M 0 le_rfl zero_lt_one mech θ hSR
  have hrev := prop3_quantity_path_rev C P
  change sellerRev M mech θ 0 = pathRev M P.P 0 C.q0 C.t0 C.ell C.t ∧ 0 ≤ C.ell at hrev
  have hsym := int_sellerRev_symmetric_SPA M P 0 le_rfl zero_lt_one
  have hmax_a : max (0 : ℝ) M.a = M.a := max_eq_right ha.le
  have hq_sym : (1 - M.F (max (0 : ℝ) M.a)) / (M.m : ℝ) = 1 / (M.m : ℝ) := by
    rw [hmax_a, M.hF_a, sub_zero]
  dsimp only at hsym; rw [hq_sym] at hsym
  have hvbar_a : C.v_bar = M.a := by
    show max (min mech.r 0) M.a = M.a; rw [hr0, min_self, max_eq_right ha.le]
  have hvh_eq : C.v_hat = C.v_bar :=
    int_v_hat_eq_v_bar_of_rho_le_r M 0 le_rfl zero_lt_one mech θ hSR (by linarith [hr0])
  have hvh_a : C.v_hat = M.a := hvh_eq.trans hvbar_a
  have hell0 : C.ell = 0 := (lemmaB1_indifferent C hvh_eq).1
  -- Market clearing at `M.a`: `C.t0 + (m - 1) * C.q0 = 1`
  have hqa_eq : C.q M.a = C.q0 := by
    have hFriv_a := C.F_riv_const_on_rho_vhat ⟨ha.le, hvh_a.symm.le⟩
    show 1 - C.F_riv M.a = C.q0; rw [hFriv_a]; ring
  have hmass : C.t0 + ((M.m : ℝ) - 1) * C.q0 = 1 := by
    have hm := C.mass_conservation (left_mem_Icc.mpr M.ha1.le) ha.le
    rw [M.hF_a, sub_zero, hqa_eq] at hm
    have ht0_eq : C.t0 = C.T M.a := by show C.T C.v_bar = C.T M.a; rw [hvbar_a]
    linarith
  -- Step 1: `σ(M.a) ≤ 0` forces `C.q0 ≤ C.t0`, hence `1 / m ≤ C.t0`
  have hσ_le : sigma M mech 0 le_rfl zero_le_one θ M.a ≤ 0 := by
    have hinit := (prop2_sigma_pos_initial M mech 0 le_rfl zero_le_one hSR).2
    have hvh_choose : hinit.choose = M.a := hvh_a
    rw [← hvh_choose]
    exact hinit.choose_spec.2.2.2.1 (by rw [hvh_choose]; exact M.ha1)
  have hF1_below : ∀ u ∈ Icc (0 : ℝ) M.a, effDist M θ 0 u = 1 - C.t0 := by
    intro u hu
    have h0 : ∫ x in u..M.a, θ.θ 0 x * M.f x = 0 := by
      rw [intervalIntegral_congr_Ioo hu.2 (g := fun _ => (0 : ℝ)) (fun x hx => by rw [M.hf_below x hx.2, mul_zero])]
      simp
    have h1 : IntervalIntegrable (fun x => θ.θ 0 x * M.f x) volume u M.a :=
      (intervalIntegrable_congr_Ioo hu.2 (fun x hx => by rw [M.hf_below x hx.2, mul_zero])).mpr intervalIntegrable_const
    have h2 : IntervalIntegrable (fun x => θ.θ 0 x * M.f x) volume M.a 1 :=
      br_theta_f_intervalIntegrable M θ 0 le_rfl M.ha1.le le_rfl
    have hsplit := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hdef : 1 - C.t0 = effDist M θ 0 M.a := by
      show 1 - (1 - effDist M θ 0 C.v_bar) = effDist M θ 0 M.a; rw [hvbar_a]; ring
    rw [hdef]; unfold effDist; rw [← hsplit, h0, zero_add]
  have hs1_ge : M.a * (1 - C.t0) ^ (M.n - 1) ≤ surplus M mech (effDist M θ 0) M.a := by
    have hc : M.a * (1 - C.t0) ^ (M.n - 1) = ∫ _ in (0 : ℝ)..M.a, (1 - C.t0) ^ (M.n - 1) ∂volume := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [hc]; unfold surplus
    have hall_int : IntervalIntegrable (alloc M mech (effDist M θ 0)) volume 0 M.a := by
      have hmono := vs_alloc_monotoneOn M mech (effDist M θ 0)
        (vs_effDist_monotoneOn θ 0) (fun x hx => effDist_nonneg θ 0 hx)
      exact (hmono.mono (by rw [uIcc_of_le ha.le]; exact fun x hx => le_trans hx.2 M.ha1.le)).intervalIntegrable
    apply intervalIntegral.integral_mono_ae_restrict ha.le intervalIntegrable_const hall_int
    have hne_0 : ∀ᵐ (u : ℝ) ∂volume, u ≠ 0 := by simp [ae_iff, measure_singleton]
    have hne_a : ∀ᵐ (u : ℝ) ∂volume, u ≠ M.a := by simp [ae_iff, measure_singleton]
    rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hne_0, hne_a] with u hu0 hua hu
    have hu_oo : u ∈ Ioo (0 : ℝ) M.a := ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hua⟩
    unfold alloc
    rw [ite_eq_right_iff.mpr fun h => absurd h (by linarith [hr0, hu_oo.1])]
    cases hfind : mech.pools.find? (fun I => decide (I.α < u ∧ u < I.β)) with
    | none =>
        rw [hF1_below u (Ioo_subset_Icc_self hu_oo)]
    | some I =>
        have hI_mem : I ∈ mech.pools := List.mem_of_find?_eq_some hfind
        have hI_in : I.α < u ∧ u < I.β :=
          of_decide_eq_true (List.find?_some (p := fun J : Pool => decide (J.α < u ∧ u < J.β)) hfind)
        have hI_bounds := mech.hpools_in I hI_mem
        have hα0 : 0 ≤ I.α := by linarith [hr0, hI_bounds.1]
        have hFα : effDist M θ 0 I.α = 1 - C.t0 := hF1_below I.α ⟨hα0, le_trans hI_in.1.le hu_oo.2.le⟩
        have hFβ_ge : 1 - C.t0 ≤ effDist M θ 0 I.β := by
          rw [← hFα]
          exact vs_effDist_monotoneOn θ 0 (le_trans (le_trans hI_in.1.le hu_oo.2.le) M.ha1.le)
            hI_bounds.2 I.hαβ.le
        have h1t_nn : 0 ≤ 1 - C.t0 := by linarith [C.t0_mem_Icc.2]
        dsimp only
        rw [hFα]
        rcases eq_or_lt_of_le hFβ_ge with hEq | hLt
        · rw [← hEq]; unfold poolAvg; simp
        · exact (poolAvg_strict_bounds M.hn h1t_nn hLt).1.le
  have hsriv_eq : surplus M (SPA 0 le_rfl zero_le_one) (FrivOf M (effDist M θ 0)) M.a =
      M.a * (1 - C.q0) ^ (M.n - 1) := by
    have hFriv_below : ∀ u ∈ Icc (0 : ℝ) M.a, FrivOf M (effDist M θ 0) u = 1 - C.q0 := by
      intro u hu
      exact C.F_riv_const_on_rho_vhat ⟨hu.1, le_trans hu.2 hvh_a.symm.le⟩
    unfold surplus
    have hcongr : ∀ u ∈ Ioo (0 : ℝ) M.a, alloc M (SPA 0 le_rfl zero_le_one) (FrivOf M (effDist M θ 0)) u =
        (1 - C.q0) ^ (M.n - 1) := by
      intro u hu; unfold alloc SPA; dsimp
      rw [ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hu.1.le), hFriv_below u (Ioo_subset_Icc_self hu)]
    rw [intervalIntegral_congr_Ioo ha.le hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hq0_le_t0 : C.q0 ≤ C.t0 := by
    unfold sigma srivOf at hσ_le
    have hpow : (1 - C.t0) ^ (M.n - 1) ≤ (1 - C.q0) ^ (M.n - 1) := by
      have : M.a * (1 - C.t0) ^ (M.n - 1) ≤ M.a * (1 - C.q0) ^ (M.n - 1) := by linarith
      exact le_of_mul_le_mul_left this ha
    by_contra hlt; push Not at hlt
    have h1q_nn : 0 ≤ 1 - C.q0 := by
      have h1 : C.F_riv M.a = 1 - C.q0 := C.F_riv_const_on_rho_vhat ⟨ha.le, hvh_a.symm.le⟩
      have hsym_riv := C.hriv_symm (rivalIdx M) (rivalIdx_ne_zero M) M.a ⟨ha.le, M.ha1.le⟩
      rw [← h1, ← hsym_riv]
      exact effDist_nonneg C.θ (rivalIdx M) M.ha1.le
    have hstrict := pow_lt_pow_left₀ (by linarith : 1 - C.q0 < 1 - C.t0) h1q_nn M.n_sub_one_ne_zero
    linarith
  have ht0_ge : 1 / (M.m : ℝ) ≤ C.t0 := by
    rw [div_le_iff₀ M.m_pos_real]
    have hm1 := M.m_sub_one_pos_real
    nlinarith [hmass, hq0_le_t0]
  have hq0_le : C.q0 ≤ 1 / (M.m : ℝ) := by
    have hm1 := M.m_sub_one_pos_real
    have hm := M.m_pos_real
    have h1 : 1 ≤ (M.m : ℝ) * C.t0 := (div_le_iff₀ hm).mp ht0_ge |> fun h => by linarith
    rw [le_div_iff₀ hm]; nlinarith [hmass]
  -- Step 2: Apply `cm_theorem2_case2_core` and drop the nonnegative `ρ*` boundary difference!
  have hB1 := lemmaB1_rent_lower_bound C ha
  rw [int_convexityGap_eq] at hB1
  have hcase2 := cm_theorem2_case2_core M P hpsi_mono hpsi_a ht0_ge C.t0_mem_Icc.2 hmass
    C.t_monotoneOn (fun q hq => C.t_mem_Icc hq) (prop3_border_q C) hB1.2 (Or.inr hrev.2)
  have h1q_ge : 1 - 1 / (M.m : ℝ) ≤ 1 - C.q0 := by linarith
  have h1m_nn : 0 ≤ 1 - 1 / (M.m : ℝ) := by
    have : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
    have : 1 / (M.m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hbd_ge : (1 / (M.m : ℝ)) * (1 - 1 / (M.m : ℝ)) ^ (M.n - 1) ≤ C.t0 * (1 - C.q0) ^ (M.n - 1) :=
    mul_le_mul ht0_ge (pow_le_pow_left₀ h1m_nn h1q_ge _) (pow_nonneg h1m_nn _) C.t0_mem_Icc.1
  have hρ_term : 0 ≤ (M.n : ℝ) * M.rhoStar * (C.t0 * (1 - C.q0) ^ (M.n - 1) -
      (1 / (M.m : ℝ)) * (1 - 1 / (M.m : ℝ)) ^ (M.n - 1)) :=
    mul_nonneg (mul_nonneg M.n_pos_real.le M.rhoStar_nonneg) (sub_nonneg.mpr hbd_ge)
  rw [hrev.1, hsym]
  unfold baselineRev at hcase2
  unfold pathRev at hcase2 ⊢
  linarith [hcase2, hρ_term]

end Section3

/-! ### Section 4: Item 4b — Finite-`n` Impossibility of Asymmetric Slack-Reserve SPAs in Covered Duopoly -/

section Section4

/-- Strict antitonicity of `br_cutoffPhi M ρ₁ ρ₂ M.n` on `[M.a, 1]` for slack reserves
`0 ≤ ρ₁ < ρ₂ < M.a`. -/
private lemma slackCutoffPhi_strictAntiOn (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    StrictAntiOn (br_cutoffPhi M ρ₁ ρ₂ M.n) (Icc M.a 1) := by
  intro w₁ hw₁ w₂ hw₂ hw12
  have hF12 : M.F w₁ < M.F w₂ := M.F_strictMonoOn hw₁ hw₂ hw12
  have hA12 : br_Ah M w₁ < br_Ah M w₂ := by unfold br_Ah; linarith
  have hA1_pos : 0 < br_Ah M w₁ := by
    unfold br_Ah; have := (M.F_mem_Icc hw₁).1; linarith
  set G₁ : ℝ → ℝ := fun v => (1 - M.F w₁) / 2 + M.F v
  set G₂ : ℝ → ℝ := fun v => (1 - M.F w₂) / 2 + M.F v
  have hG1c : ContinuousOn (fun v => G₁ v ^ (M.n - 1)) (Icc ρ₁ w₁) :=
    (continuousOn_const.add ((br_F_continuousOn_zero_one M).mono (Icc_subset_Icc hρ1_0 hw₁.2))).pow _
  have hG2c : ContinuousOn (fun v => G₂ v ^ (M.n - 1)) (Icc ρ₁ w₂) :=
    (continuousOn_const.add ((br_F_continuousOn_zero_one M).mono (Icc_subset_Icc hρ1_0 hw₂.2))).pow _
  have hG2_nn : ∀ v ∈ Icc ρ₁ w₂, 0 ≤ G₂ v := fun v hv => by
    have h1 := (br_F_mem_Icc_zero_one M ⟨by linarith [hρ1_0, hv.1], le_trans hv.2 hw₂.2⟩).1
    have h2 := (M.F_mem_Icc hw₂).2
    dsimp [G₂]; linarith
  have hρ1w1 : ρ₁ ≤ w₁ := by linarith [hρ12, hρ2_a, hw₁.1]
  have hsplit : ∫ v in ρ₁..w₂, G₂ v ^ (M.n - 1) =
      (∫ v in ρ₁..w₁, G₂ v ^ (M.n - 1)) + ∫ v in w₁..w₂, G₂ v ^ (M.n - 1) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((hG2c.mono (by rw [uIcc_of_le hρ1w1]; exact Icc_subset_Icc le_rfl hw12.le)).intervalIntegrable)
      ((hG2c.mono (by rw [uIcc_of_le hw12.le]; exact Icc_subset_Icc hρ1w1 le_rfl)).intervalIntegrable)).symm
  have hI_le1 : ∫ v in ρ₁..w₁, G₂ v ^ (M.n - 1) ≤ ∫ v in ρ₁..w₁, G₁ v ^ (M.n - 1) := by
    apply intervalIntegral.integral_mono_on hρ1w1
      ((hG2c.mono (by rw [uIcc_of_le hρ1w1]; exact Icc_subset_Icc le_rfl hw12.le)).intervalIntegrable)
      ((hG1c.mono (by rw [uIcc_of_le hρ1w1])).intervalIntegrable)
    intro v hv
    exact pow_le_pow_left₀ (hG2_nn v ⟨hv.1, le_trans hv.2 hw12.le⟩) (by dsimp [G₁, G₂]; linarith) _
  have hI_lt2 : ∫ v in w₁..w₂, G₂ v ^ (M.n - 1) < (w₂ - w₁) * br_Ah M w₂ ^ (M.n - 1) := by
    have hsub : 0 < ∫ v in w₁..w₂, (br_Ah M w₂ ^ (M.n - 1) - G₂ v ^ (M.n - 1)) := by
      apply intervalIntegral.integral_pos hw12
        (continuousOn_const.sub (hG2c.mono (Icc_subset_Icc hρ1w1 le_rfl)))
      · intro v hv
        have hFv : M.F v ≤ M.F w₂ :=
          M.F_strictMonoOn.monotoneOn ⟨le_trans hw₁.1 hv.1.le, le_trans hv.2 hw₂.2⟩ hw₂ hv.2
        have hle : G₂ v ≤ br_Ah M w₂ := by unfold br_Ah; dsimp [G₂]; linarith
        simp only [Pi.sub_apply]
        linarith [pow_le_pow_left₀ (hG2_nn v ⟨by linarith [hρ1w1, hv.1], hv.2⟩) hle (M.n - 1)]
      · let vm := (w₁ + w₂) / 2
        refine ⟨vm, ⟨by dsimp [vm]; linarith, by dsimp [vm]; linarith⟩, ?_⟩
        have hFlt : M.F vm < M.F w₂ :=
          M.F_strictMonoOn ⟨by dsimp [vm]; linarith [hw₁.1, hw12], by dsimp [vm]; linarith [hw₂.2, hw12]⟩
            hw₂ (by dsimp [vm]; linarith)
        have hlt : G₂ vm < br_Ah M w₂ := by unfold br_Ah; dsimp [G₂]; linarith
        have hplt : G₂ vm ^ (M.n - 1) < br_Ah M w₂ ^ (M.n - 1) :=
          pow_lt_pow_left₀ hlt (hG2_nn vm ⟨by dsimp [vm]; linarith [hρ1w1, hw12], by dsimp [vm]; linarith [hw12]⟩)
            M.n_sub_one_ne_zero
        simp only [Pi.sub_apply]; linarith
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((hG2c.mono (by rw [uIcc_of_le hw12.le]; exact Icc_subset_Icc hρ1w1 le_rfl)).intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul] at hsub
    linarith
  have hR_le : (w₁ - ρ₂) * br_Ah M w₁ ^ (M.n - 1) ≤ (w₁ - ρ₂) * br_Ah M w₂ ^ (M.n - 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA1_pos.le hA12.le _) (by linarith [hρ2_a, hw₁.1])
  unfold br_cutoffPhi
  change (∫ v in ρ₁..w₂, G₂ v ^ (M.n - 1)) - (w₂ - ρ₂) * br_Ah M w₂ ^ (M.n - 1) <
    (∫ v in ρ₁..w₁, G₁ v ^ (M.n - 1)) - (w₁ - ρ₂) * br_Ah M w₁ ^ (M.n - 1)
  rw [hsplit]; linarith

/-- Existence and uniqueness of the interior indifference cutoff `w* ∈ (M.a, 1)` for any
asymmetric slack-reserve duopoly profile `0 ≤ ρ₁ < ρ₂ < M.a`. -/
private lemma exists_unique_slackW (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    ∃! w ∈ Ioo M.a 1, br_cutoffPhi M ρ₁ ρ₂ M.n w = 0 := by
  have hcont : ContinuousOn (br_cutoffPhi M ρ₁ ρ₂ M.n) (Icc M.a 1) :=
    (br_cutoffPhi_continuousOn M M.n M.hn hρ1_0 hρ12 (lt_trans hρ2_a M.ha1)).mono
      (Icc_subset_Icc hρ2_a.le le_rfl)
  have hanti := slackCutoffPhi_strictAntiOn M hρ1_0 hρ12 hρ2_a
  have hphi_a : 0 < br_cutoffPhi M ρ₁ ρ₂ M.n M.a := by
    unfold br_cutoffPhi br_Ah
    rw [M.hF_a, sub_zero, add_zero]
    have hcongr : ∀ v ∈ Ioo ρ₁ M.a, ((1 : ℝ) / 2 + M.F v) ^ (M.n - 1) = (1 / 2 : ℝ) ^ (M.n - 1) := by
      intro v hv; rw [M.hF_below v hv.2.le, add_zero]
    rw [intervalIntegral_congr_Ioo (by linarith : ρ₁ ≤ M.a) hcongr,
      intervalIntegral.integral_const, smul_eq_mul]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ (M.n - 1) := by positivity
    nlinarith [hρ12, hpow]
  have hphi_1 : br_cutoffPhi M ρ₁ ρ₂ M.n 1 < 0 := by
    unfold br_cutoffPhi br_Ah
    rw [M.hF_1, sub_self, zero_div]
    simp only [zero_add, show (1 + 1 : ℝ) / 2 = 1 by norm_num, one_pow, mul_one]
    have hFc : ContinuousOn (fun v => M.F v ^ (M.n - 1)) (Icc ρ₁ 1) :=
      ((br_F_continuousOn_zero_one M).mono (Icc_subset_Icc hρ1_0 le_rfl)).pow _
    have hsplit : ∫ v in ρ₁..1, M.F v ^ (M.n - 1) =
        (∫ v in ρ₁..M.a, M.F v ^ (M.n - 1)) + ∫ v in M.a..1, M.F v ^ (M.n - 1) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hFc.mono (by rw [uIcc_of_le (by linarith : ρ₁ ≤ M.a)]; exact Icc_subset_Icc le_rfl M.ha1.le)).intervalIntegrable)
        ((hFc.mono (by rw [uIcc_of_le M.ha1.le]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable)).symm
    have hlow : ∫ v in ρ₁..M.a, M.F v ^ (M.n - 1) = 0 := by
      rw [intervalIntegral_congr_Ioo (by linarith : ρ₁ ≤ M.a) (g := fun _ => (0 : ℝ)) (fun v hv => by
        rw [M.hF_below v hv.2.le, zero_pow M.n_sub_one_ne_zero]), intervalIntegral.integral_zero]
    have hhi : ∫ v in M.a..1, M.F v ^ (M.n - 1) ≤ 1 - M.a := by
      have h1 : ∫ _ in M.a..1, (1 : ℝ) ∂volume = 1 - M.a := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [← h1]
      exact intervalIntegral.integral_mono_on M.ha1.le
        ((hFc.mono (by rw [uIcc_of_le M.ha1.le]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable)
        intervalIntegrable_const
        (fun v hv => pow_le_one₀ (M.F_mem_Icc hv).1 (M.F_mem_Icc hv).2)
    linarith [hsplit, hlow, hhi, hρ2_a]
  obtain ⟨w, hw_cc, hw_eq⟩ := intermediate_value_Icc' M.ha1.le hcont ⟨hphi_1.le, hphi_a.le⟩
  have hw_oo : w ∈ Ioo M.a 1 := by
    refine ⟨lt_of_le_of_ne hw_cc.1 ?_, lt_of_le_of_ne hw_cc.2 ?_⟩
    · intro h; rw [← h] at hw_eq; linarith
    · intro h; rw [h] at hw_eq; linarith
  refine ⟨w, ⟨hw_oo, hw_eq⟩, fun w' ⟨hw'_oo, hw'_eq⟩ => ?_⟩
  exact hanti.injOn (Ioo_subset_Icc_self hw'_oo) (Ioo_subset_Icc_self hw_oo) (hw'_eq.trans hw_eq.symm)

open scoped Classical in
/-- Interior indifference cutoff `w* ∈ (M.a, 1)` for slack reserves `0 ≤ ρ₁ < ρ₂ < M.a`. -/
noncomputable def slackW (M : Market) (ρ₁ ρ₂ : ℝ) : ℝ :=
  if h : 0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < M.a
  then (exists_unique_slackW M h.1 h.2.1 h.2.2).choose else (M.a + 1) / 2

private lemma slackW_spec (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    slackW M ρ₁ ρ₂ ∈ Ioo M.a 1 ∧ br_cutoffPhi M ρ₁ ρ₂ M.n (slackW M ρ₁ ρ₂) = 0 := by
  unfold slackW
  simp only [hρ1_0, hρ12, hρ2_a, and_self, ↓reduceDIte]
  exact (exists_unique_slackW M hρ1_0 hρ12 hρ2_a).choose_spec.1

/-- Baseline upper-tail share `q* = (1 - F(w*)) / 2 ∈ (0, 1/2)`. -/
noncomputable def slackQw (M : Market) (ρ₁ ρ₂ : ℝ) : ℝ :=
  (1 - M.F (slackW M ρ₁ ρ₂)) / 2

/-- Baseline effective distribution at cutoff `A* = 1 - q* = (1 + F(w*)) / 2 ∈ (1/2, 1)`. -/
noncomputable def slackA (M : Market) (ρ₁ ρ₂ : ℝ) : ℝ :=
  1 - slackQw M ρ₁ ρ₂

private lemma slackQw_A_bounds (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    0 < M.F w ∧ M.F w < 1 ∧ 0 < q ∧ q < 1 / 2 ∧
    1 / 2 < A ∧ A < 1 ∧ A = br_Ah M w ∧ M.F w = 1 - 2 * q ∧ q + M.F w = A := by
  have hw := (slackW_spec M hρ1_0 hρ12 hρ2_a).1
  have hF0 : 0 < M.F (slackW M ρ₁ ρ₂) := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) (Ioo_subset_Icc_self hw) hw.1
  have hF1 : M.F (slackW M ρ₁ ρ₂) < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn (Ioo_subset_Icc_self hw) (right_mem_Icc.mpr M.ha1.le) hw.2
  dsimp only [slackQw, slackA, br_Ah]
  refine ⟨hF0, hF1, by linarith, by linarith, by linarith, by linarith, by ring, by ring, by ring⟩

/-- Baseline `asymBaseVisit M (slackW M ρ₁ ρ₂)` is `IsSR` for `(SPA ρ₁, SPA ρ₂)`. -/
private lemma slackBase_isSR (M : Market) (hm : M.m = 2) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    IsSR M (duopolySPAProfile M ρ₁ ρ₂ hρ1_0 (by linarith [M.ha1]) (by linarith) (by linarith [M.ha1]))
      (asymBaseVisit M (slackW M ρ₁ ρ₂)) := by
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  set w := slackW M ρ₁ ρ₂
  have hρ1_1 : ρ₁ ≤ 1 := by linarith [M.ha1]
  have hρ2_0 : 0 ≤ ρ₂ := by linarith
  have hρ2_1 : ρ₂ ≤ 1 := by linarith [M.ha1]
  have hbal : ∫ u in ρ₁..w, ((1 - M.F w) / 2 + M.F u) ^ (M.n - 1) = (w - ρ₂) * br_Ah M w ^ (M.n - 1) := by
    have h := hws.2; unfold br_cutoffPhi at h; linarith
  have hprof_eq : duopolySPAProfile M ρ₁ ρ₂ hρ1_0 hρ1_1 hρ2_0 hρ2_1 =
      fun j => if j = seller0 M then br_spa ρ₁ else br_spa ρ₂ := by
    funext j; unfold duopolySPAProfile; rw [br_spa_eq hρ1_0 hρ1_1, br_spa_eq hρ2_0 hρ2_1]
  rw [hprof_eq]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
  have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
  have hsurp := br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv.2
  have hnot1 : ¬v ≤ ρ₁ := not_le.mpr (by linarith [hv.1, hρ12, hρ2_a])
  have hnot2 : ¬v ≤ ρ₂ := not_le.mpr (by linarith [hv.1, hρ2_a])
  have hs_le : surplus M (br_spa ρ₂) (effDist M (asymBaseVisit M w) (rivalIdx M)) v ≤
      surplus M (br_spa ρ₁) (effDist M (asymBaseVisit M w) (seller0 M)) v := by
    rw [hsurp.1, hsurp.2 (rivalIdx M) (rivalIdx_ne_seller0 M)]
    simp only [hnot1, hnot2, ↓reduceIte]
    by_cases hvw : v ≤ w
    · simp only [hvw, ↓reduceIte]
      have hFc : ContinuousOn (fun u => ((1 - M.F w) / 2 + M.F u) ^ (M.n - 1)) (Icc ρ₁ w) :=
        (continuousOn_const.add ((br_F_continuousOn_zero_one M).mono (Icc_subset_Icc hρ1_0 hws.1.2.le))).pow _
      have hsplit : ∫ u in ρ₁..w, ((1 - M.F w) / 2 + M.F u) ^ (M.n - 1) =
          (∫ u in ρ₁..v, ((1 - M.F w) / 2 + M.F u) ^ (M.n - 1)) +
          ∫ u in v..w, ((1 - M.F w) / 2 + M.F u) ^ (M.n - 1) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((hFc.mono (by rw [uIcc_of_le (by linarith : ρ₁ ≤ v)]; exact Icc_subset_Icc le_rfl hvw)).intervalIntegrable)
          ((hFc.mono (by rw [uIcc_of_le hvw]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable)).symm
      have hle : ∫ u in v..w, ((1 - M.F w) / 2 + M.F u) ^ (M.n - 1) ≤ (w - v) * br_Ah M w ^ (M.n - 1) := by
        have hc : ∫ _ in v..w, br_Ah M w ^ (M.n - 1) ∂volume = (w - v) * br_Ah M w ^ (M.n - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        rw [← hc]
        apply intervalIntegral.integral_mono_on hvw
          ((hFc.mono (by rw [uIcc_of_le hvw]; exact Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable)
          intervalIntegrable_const
        intro u hu
        have hFu : M.F u ≤ M.F w :=
          M.F_strictMonoOn.monotoneOn ⟨le_trans hv.1 hu.1, le_trans hu.2 hws.1.2.le⟩ (Ioo_subset_Icc_self hws.1) hu.2
        have hnn : 0 ≤ (1 - M.F w) / 2 + M.F u := by
          have := (M.F_mem_Icc ⟨le_trans hv.1 hu.1, le_trans hu.2 hws.1.2.le⟩).1
          have := (M.F_mem_Icc (Ioo_subset_Icc_self hws.1)).2
          linarith
        exact pow_le_pow_left₀ hnn (by unfold br_Ah; linarith) _
      linarith
    · simp only [hvw, ↓reduceIte, hbal]; exact le_rfl
  by_cases hj : j = seller0 M
  · subst hj
    by_cases hk : k = seller0 M
    · subst hk; exact le_rfl
    · rw [duopoly_eq_rivalIdx hm hk]; simp only [rivalIdx_ne_seller0 M, ↓reduceIte]; exact hs_le
  · have hjr := duopoly_eq_rivalIdx hm hj; subst hjr
    have hgt : w < v := by
      by_contra hle; push Not at hle
      have hθ : (asymBaseVisit M w).θ (rivalIdx M) v = 0 := by
        unfold asymBaseVisit; rw [br_visit_rival M hm _ _ _ _ (rivalIdx_ne_seller0 M)]; simp [hle]
      linarith
    by_cases hk : k = seller0 M
    · subst hk
      simp only [rivalIdx_ne_seller0 M, ↓reduceIte]
      rw [hsurp.1, hsurp.2 (rivalIdx M) (rivalIdx_ne_seller0 M)]
      simp only [hnot1, hnot2, not_le.mpr hgt, ↓reduceIte, hbal]; exact le_rfl
    · rw [duopoly_eq_rivalIdx hm hk]

/-- Strict monotonicity of `δ ↦ poolAvg n (A - δ) (A + ε)` on `[0, A]`. -/
private lemma poolAvg_left_strictAnti (n : ℕ) (hn : 2 ≤ n) {A ε : ℝ} (hε : 0 < ε) :
    StrictAntiOn (fun δ => poolAvg n (A - δ) (A + ε)) (Icc 0 A) := by
  intro d₁ hd₁ d₂ hd₂ hd12
  dsimp only
  rw [poolAvg_eq_sum n (by omega), poolAvg_eq_sum n (by omega)]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine div_lt_div_of_pos_right ?_ hnR
  apply Finset.sum_lt_sum
  · intro k _
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by linarith [hd₂.2]) (by linarith) k) (pow_nonneg (by linarith [hd₁.1, hd₁.2]) _)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_one]
    exact mul_lt_mul_of_pos_right (by linarith) (pow_pos (by linarith [hd₁.1, hd₁.2]) _)

/-- For small `ε > 0`, there is a unique `δ₊ ∈ (0, 2 ε)` solving
`poolAvg M.n (A* - δ₊) (A* + ε) = A* ^ (M.n - 1)`, with `|δ₊ - ε| ≤ C_δ * ε²`. -/
private lemma exists_slackDelta_spec (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    ∃ (ε₀ Cδ : ℝ), 0 < ε₀ ∧ ε₀ ≤ min (q / 2) ((1 - 2 * q) / 4) ∧ ε₀ ≤ 1 / 8 ∧ 0 ≤ Cδ ∧
      ∀ ε ∈ Ioo (0 : ℝ) ε₀,
        ∃! δ ∈ Ioo (0 : ℝ) (2 * ε),
          poolAvg M.n (A - δ) (A + ε) = A ^ (M.n - 1) ∧ |δ - ε| ≤ Cδ * ε ^ 2 := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hn1 : (0 : ℝ) < (M.n : ℝ) - 1 := M.n_sub_one_pos_real
  obtain ⟨Cp, hCp, hp_bnd⟩ := poolAvg_first_order_bound M.n M.hn A
  let K : ℝ := ((M.n : ℝ) - 1) * A ^ (M.n - 2)
  have hKpos : 0 < K := mul_pos hn1 (pow_pos hApos _)
  let ε₁ : ℝ := min (q / 2) ((1 - 2 * q) / 4)
  have hε1 : 0 < ε₁ := lt_min (by linarith [hb.2.2.1]) (by linarith [hb.2.2.2.1])
  let ε₂ : ℝ := K / (20 * (Cp + 1))
  have hε2 : 0 < ε₂ := by positivity
  let ε₀ : ℝ := min (min ε₁ (1 / 8)) ε₂
  have hε0 : 0 < ε₀ := lt_min (lt_min hε1 (by norm_num)) hε2
  refine ⟨ε₀, 18 * Cp / K, hε0, le_trans (min_le_left _ _) (min_le_left _ _),
    le_trans (min_le_left _ _) (min_le_right _ _), by positivity, fun ε hε => ?_⟩
  have hε_le8 : ε < 1 / 8 := lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  have hε_le2 : ε < ε₂ := lt_of_lt_of_le hε.2 (min_le_right _ _)
  have h2ε_leA : 2 * ε ≤ A := by linarith [hb.2.2.2.2.1, hε_le8]
  have hcont : ContinuousOn (fun δ => poolAvg M.n (A - δ) (A + ε)) (Icc 0 (2 * ε)) := by
    have heq : ∀ δ, poolAvg M.n (A - δ) (A + ε) =
        (∑ k ∈ Finset.range M.n, (A - δ) ^ k * (A + ε) ^ (M.n - 1 - k)) / (M.n : ℝ) :=
      fun δ => poolAvg_eq_sum M.n (by have := M.hn; omega) (A - δ) (A + ε)
    simp_rw [heq]
    refine ContinuousOn.div_const ?_ _
    exact continuousOn_finset_sum_local _ (fun k _ =>
      ((continuousOn_const.sub continuousOn_id).pow k).mul continuousOn_const)
  have hanti : StrictAntiOn (fun δ => poolAvg M.n (A - δ) (A + ε)) (Icc 0 (2 * ε)) :=
    (poolAvg_left_strictAnti M.n M.hn hε.1).mono (Icc_subset_Icc le_rfl h2ε_leA)
  have hval0 : A ^ (M.n - 1) < poolAvg M.n (A - 0) (A + ε) := by
    rw [sub_zero]; exact (poolAvg_strict_bounds M.hn hApos.le (by linarith [hε.1])).1
  have hval2 : poolAvg M.n (A - 2 * ε) (A + ε) < A ^ (M.n - 1) := by
    have h2e : |(-2 * ε : ℝ)| = 2 * ε := by rw [neg_mul, abs_neg, abs_of_pos (by linarith [hε.1])]
    have hb2 := hp_bnd (-2 * ε) ε (by rw [h2e]; linarith [hε_le8]) (by rw [abs_of_pos hε.1]; linarith [hε_le8])
    rw [show A + -2 * ε = A - 2 * ε by ring, h2e, abs_of_pos hε.1] at hb2
    have hup := (abs_le.mp hb2).2
    have h1 : 9 * Cp * ε ^ 2 < (K / 2) * ε := by
      have hmul : ε * (20 * (Cp + 1)) < K := (lt_div_iff₀ (by positivity)).mp hε_le2
      have h9 : 9 * Cp * ε < K / 2 := by nlinarith [hCp, hε.1, hmul]
      nlinarith [hε.1, h9]
    have hlin : ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((-2 * ε + ε) / 2) = -(K / 2) * ε := by dsimp [K]; ring
    have hsq : Cp * (2 * ε + ε) ^ 2 = 9 * Cp * ε ^ 2 := by ring
    linarith [hup, h1, hlin, hsq]
  obtain ⟨δ, hδ_cc, hδ_eq⟩ :=
    intermediate_value_Icc' (by linarith [hε.1] : (0 : ℝ) ≤ 2 * ε) hcont ⟨hval2.le, hval0.le⟩
  have hδ_oo : δ ∈ Ioo (0 : ℝ) (2 * ε) := by
    refine ⟨lt_of_le_of_ne hδ_cc.1 ?_, lt_of_le_of_ne hδ_cc.2 ?_⟩
    · intro h; rw [← h] at hδ_eq; linarith
    · intro h; rw [h] at hδ_eq; linarith
  have hquad : ∀ d ∈ Ioo (0 : ℝ) (2 * ε), poolAvg M.n (A - d) (A + ε) = A ^ (M.n - 1) →
      |d - ε| ≤ (18 * Cp / K) * ε ^ 2 := by
    intro d hd hdeq
    have hda : |-d| = d := by rw [abs_neg, abs_of_pos hd.1]
    have hbd := hp_bnd (-d) ε (by rw [hda]; linarith [hd.2, hε_le8]) (by rw [abs_of_pos hε.1]; linarith [hε_le8])
    rw [show A + -d = A - d by ring, hdeq, hda, abs_of_pos hε.1] at hbd
    have hsimp : A ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((-d + ε) / 2) =
        (K / 2) * (d - ε) := by dsimp [K]; ring
    rw [hsimp, abs_mul, abs_of_pos (half_pos hKpos)] at hbd
    have hsq : (d + ε) ^ 2 ≤ 9 * ε ^ 2 := by nlinarith [hd.1, hd.2, hε.1]
    have hle : (K / 2) * |d - ε| ≤ 9 * Cp * ε ^ 2 := by nlinarith [hCp, hbd, hsq]
    rw [show (18 * Cp / K) * ε ^ 2 = (9 * Cp * ε ^ 2) / (K / 2) by field_simp [hKpos.ne']; ring]
    exact (le_div_iff₀ (half_pos hKpos)).mpr (by linarith)
  refine ⟨δ, ⟨hδ_oo, hδ_eq, hquad δ hδ_oo hδ_eq⟩, fun d ⟨hd_oo, hd_eq, _⟩ => ?_⟩
  exact hanti.injOn (Ioo_subset_Icc_self hd_oo) (Ioo_subset_Icc_self hδ_oo) (hd_eq.trans hδ_eq.symm)

open scoped Classical in
/-- Upper bound `ε_max > 0` for the straddling-pool deviation in Section 4, ensuring both
`δ₊(ε) ∈ (0, 2 ε)` and `r₁(ε) < ρ₂`. -/
private noncomputable def slackEpsMax (M : Market) (ρ₁ ρ₂ : ℝ) : ℝ :=
  if h : 0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < M.a then
    min (exists_slackDelta_spec M h.1 h.2.1 h.2.2).choose
      ((M.exists_f_min.choose * (ρ₂ - ρ₁) * slackQw M ρ₁ ρ₂ ^ (M.n - 1)) / 4)
  else 0

private lemma slackEpsMax_le_deltaBound (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    slackEpsMax M ρ₁ ρ₂ ≤ (exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose := by
  unfold slackEpsMax
  simp only [hρ1_0, hρ12, hρ2_a, and_self, ↓reduceDIte]
  exact min_le_left _ _

open scoped Classical in
private noncomputable def slackDelta (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ :=
  if h : (0 ≤ ρ₁ ∧ ρ₁ < ρ₂ ∧ ρ₂ < M.a) ∧ 0 < ε ∧ ε < slackEpsMax M ρ₁ ρ₂ then
    ((exists_slackDelta_spec M h.1.1 h.1.2.1 h.1.2.2).choose_spec.choose_spec.2.2.2.2 ε
      ⟨h.2.1, lt_of_lt_of_le h.2.2 (slackEpsMax_le_deltaBound M h.1.1 h.1.2.1 h.1.2.2)⟩).choose
  else ε

private lemma slackEpsMax_pos (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    0 < slackEpsMax M ρ₁ ρ₂ := by
  unfold slackEpsMax
  simp only [hρ1_0, hρ12, hρ2_a, and_self, ↓reduceDIte]
  have hε0 := (exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose_spec.choose_spec.1
  have hfmin := M.exists_f_min.choose_spec.1
  have hqpos := (slackQw_A_bounds M hρ1_0 hρ12 hρ2_a).2.2.1
  have : 0 < ρ₂ - ρ₁ := sub_pos.mpr hρ12
  exact lt_min hε0 (by positivity)

private lemma slackDelta_spec (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    ∃ Cδ ≥ 0, ∀ ε ∈ Ioo (0 : ℝ) (slackEpsMax M ρ₁ ρ₂),
      slackDelta M ρ₁ ρ₂ ε ∈ Ioo (0 : ℝ) (2 * ε) ∧
      poolAvg M.n (slackA M ρ₁ ρ₂ - slackDelta M ρ₁ ρ₂ ε) (slackA M ρ₁ ρ₂ + ε) =
        slackA M ρ₁ ρ₂ ^ (M.n - 1) ∧
      |slackDelta M ρ₁ ρ₂ ε - ε| ≤ Cδ * ε ^ 2 := by
  have hspec := (exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose_spec.choose_spec
  refine ⟨(exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose_spec.choose, hspec.2.2.2.1, fun ε hε => ?_⟩
  unfold slackDelta
  simp only [hρ1_0, hρ12, hρ2_a, hε.1, hε.2, and_self, ↓reduceDIte]
  have hε_in : ε ∈ Ioo (0 : ℝ) (exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose :=
    ⟨hε.1, lt_of_lt_of_le hε.2 (by
      unfold slackEpsMax; simp only [hρ1_0, hρ12, hρ2_a, and_self, ↓reduceDIte]; exact min_le_left _ _)⟩
  exact (hspec.2.2.2.2 ε hε_in).choose_spec.1

/-- Deviation coordinates for the Section 4 straddling-pool deviation `(r₁(ε), {(α(ε), β(ε))})`. -/
noncomputable def slackQa (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ := slackQw M ρ₁ ρ₂ - ε
noncomputable def slackThat (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ := slackQw M ρ₁ ρ₂ + slackDelta M ρ₁ ρ₂ ε
noncomputable def slackAlpha (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ :=
  M.invF (1 - slackThat M ρ₁ ρ₂ ε - slackQw M ρ₁ ρ₂)
noncomputable def slackV2 (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ :=
  M.invF (1 - slackQa M ρ₁ ρ₂ ε - slackQw M ρ₁ ρ₂)
noncomputable def slackVa (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ :=
  M.invF (1 - 2 * slackQa M ρ₁ ρ₂ ε)

noncomputable def slackBeta (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ :=
  slackVa M ρ₁ ρ₂ ε -
    (∫ v in slackV2 M ρ₁ ρ₂ ε..slackVa M ρ₁ ρ₂ ε,
        ((slackQa M ρ₁ ρ₂ ε + M.F v) ^ (M.n - 1) - slackA M ρ₁ ρ₂ ^ (M.n - 1))) /
      ((1 - slackQa M ρ₁ ρ₂ ε) ^ (M.n - 1) - slackA M ρ₁ ρ₂ ^ (M.n - 1))

noncomputable def slackR1 (M : Market) (ρ₁ ρ₂ ε : ℝ) : ℝ :=
  ρ₁ + (∫ v in slackAlpha M ρ₁ ρ₂ ε..slackW M ρ₁ ρ₂,
          (slackA M ρ₁ ρ₂ ^ (M.n - 1) - (slackQw M ρ₁ ρ₂ + M.F v) ^ (M.n - 1))) /
        slackQw M ρ₁ ρ₂ ^ (M.n - 1)

noncomputable def slackDevMech (M : Market) (ρ₁ ρ₂ ε : ℝ) : HierarchicalMech :=
  br_onePool (slackR1 M ρ₁ ρ₂ ε) (slackAlpha M ρ₁ ρ₂ ε) (slackBeta M ρ₁ ρ₂ ε)

noncomputable def slackDevVisit (M : Market) (ρ₁ ρ₂ ε : ℝ) : VisitStrategy M :=
  br_visit M
    (fun v => if v ≤ slackV2 M ρ₁ ρ₂ ε then 1
              else if v < slackVa M ρ₁ ρ₂ ε then 0 else 1 / 2)
    (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const))
    (fun v => by split_ifs <;> norm_num)
    (fun v => by split_ifs <;> norm_num)

/-- Full coordinate ordering and identities for the Section 4 deviation when `ε ∈ (0, slackEpsMax)`. -/
private lemma slackDev_coords (M : Market) {ρ₁ ρ₂ ε : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a)
    (hε0 : 0 < ε) (hεm : ε < slackEpsMax M ρ₁ ρ₂) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    let δ := slackDelta M ρ₁ ρ₂ ε
    let qa := slackQa M ρ₁ ρ₂ ε
    let α := slackAlpha M ρ₁ ρ₂ ε
    let v₂ := slackV2 M ρ₁ ρ₂ ε
    let β := slackBeta M ρ₁ ρ₂ ε
    let va := slackVa M ρ₁ ρ₂ ε
    let r₁ := slackR1 M ρ₁ ρ₂ ε
    ρ₁ < r₁ ∧ r₁ < ρ₂ ∧ M.a < α ∧ α < w ∧ w < v₂ ∧ v₂ < β ∧ β < va ∧ va < 1 ∧
    0 < qa ∧ qa < q ∧
    M.F α = M.F w - δ ∧ M.F v₂ = M.F w + ε ∧ M.F va = M.F w + 2 * ε ∧
    poolAvg M.n (A - δ) (A + ε) = A ^ (M.n - 1) ∧
    (r₁ - ρ₁) * q ^ (M.n - 1) = ∫ v in α..w, (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) ∧
    (β - v₂) * A ^ (M.n - 1) + (va - β) * (1 - qa) ^ (M.n - 1) =
      ∫ v in v₂..va, (qa + M.F v) ^ (M.n - 1) := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  obtain ⟨_, _, hδs⟩ := slackDelta_spec M hρ1_0 hρ12 hρ2_a
  have hδ := hδs ε ⟨hε0, hεm⟩
  have hε_le_base : ε < min (slackQw M ρ₁ ρ₂ / 2) ((1 - 2 * slackQw M ρ₁ ρ₂) / 4) := by
    have hsp := (exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose_spec.choose_spec
    have h1 : ε < (exists_slackDelta_spec M hρ1_0 hρ12 hρ2_a).choose :=
      lt_of_lt_of_le hεm (by unfold slackEpsMax; simp only [hρ1_0, hρ12, hρ2_a, and_self, ↓reduceDIte]; exact min_le_left _ _)
    exact lt_of_lt_of_le h1 hsp.2.1
  have hε_q : ε < slackQw M ρ₁ ρ₂ / 2 := lt_of_lt_of_le hε_le_base (min_le_left _ _)
  have hε_F : ε < (1 - 2 * slackQw M ρ₁ ρ₂) / 4 := lt_of_lt_of_le hε_le_base (min_le_right _ _)
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set δ := slackDelta M ρ₁ ρ₂ ε
  set qa := slackQa M ρ₁ ρ₂ ε
  set α := slackAlpha M ρ₁ ρ₂ ε
  set v₂ := slackV2 M ρ₁ ρ₂ ε
  set β := slackBeta M ρ₁ ρ₂ ε
  set va := slackVa M ρ₁ ρ₂ ε
  set r₁ := slackR1 M ρ₁ ρ₂ ε
  have hqa0 : 0 < qa := by dsimp [qa]; unfold slackQa; linarith [hε_q, hb.2.2.1]
  have hqaq : qa < q := by dsimp [qa]; unfold slackQa; linarith
  have hy_α_0 : 0 < 1 - slackThat M ρ₁ ρ₂ ε - q := by unfold slackThat; linarith [hδ.1.2, hε_F]
  have hy_α_1 : 1 - slackThat M ρ₁ ρ₂ ε - q < M.F w := by unfold slackThat; linarith [hδ.1.1, hb.2.2.2.2.2.2.2.1]
  have hy_v2_gt : M.F w < 1 - qa - q := by dsimp [qa]; unfold slackQa; linarith [hb.2.2.2.2.2.2.2.1]
  have hy_v2_lt : 1 - qa - q < 1 - 2 * qa := by dsimp [qa]; unfold slackQa; linarith
  have hy_va_lt : 1 - 2 * qa < 1 := by linarith [hqa0]
  have hFα : M.F α = M.F w - δ := by
    dsimp [α, δ]; unfold slackAlpha
    rw [M.F_invF hy_α_0.le (by linarith [hy_α_1, hb.2.1])]
    unfold slackThat; dsimp [w, q]; linarith [hb.2.2.2.2.2.2.2.1]
  have hFv2 : M.F v₂ = M.F w + ε := by
    dsimp [v₂]; unfold slackV2
    rw [M.F_invF (by linarith [hb.1, hy_v2_gt]) (by linarith [hy_v2_lt, hy_va_lt])]
    dsimp [w, q, qa, slackQa]; linarith [hb.2.2.2.2.2.2.2.1]
  have hFva : M.F va = M.F w + 2 * ε := by
    dsimp [va]; unfold slackVa
    rw [M.F_invF (by linarith [hb.1, hy_v2_gt, hy_v2_lt]) hy_va_lt.le]
    dsimp [w, q, qa, slackQa]; linarith [hb.2.2.2.2.2.2.2.1]
  have ha_α : M.a < α := by
    dsimp [α]; unfold slackAlpha
    have h0 : M.invF 0 = M.a := by have h := M.invF_F (left_mem_Icc.mpr M.ha1.le); rwa [M.hF_a] at h
    rw [← h0]; exact M.invF_strictMonoOn (left_mem_Icc.mpr zero_le_one) ⟨hy_α_0.le, by linarith [hy_α_1, hb.2.1]⟩ hy_α_0
  have hα_w : α < w := by
    dsimp [α]; unfold slackAlpha
    rw [← M.invF_F (Ioo_subset_Icc_self hws.1)]
    exact M.invF_strictMonoOn ⟨hy_α_0.le, by linarith [hy_α_1, hb.2.1]⟩ ⟨hb.1.le, hb.2.1.le⟩ hy_α_1
  have hw_v2 : w < v₂ := by
    dsimp [v₂]; unfold slackV2
    rw [← M.invF_F (Ioo_subset_Icc_self hws.1)]
    exact M.invF_strictMonoOn ⟨hb.1.le, hb.2.1.le⟩ ⟨by linarith [hb.1, hy_v2_gt], by linarith [hy_v2_lt, hy_va_lt]⟩ hy_v2_gt
  have hv2_va : v₂ < va := by
    dsimp [v₂, va]; unfold slackV2 slackVa
    exact M.invF_strictMonoOn ⟨by linarith [hb.1, hy_v2_gt], by linarith [hy_v2_lt, hy_va_lt]⟩
      ⟨by linarith [hb.1, hy_v2_gt, hy_v2_lt], hy_va_lt.le⟩ hy_v2_lt
  have hva_1 : va < 1 := by
    dsimp [va]; unfold slackVa
    have h1 : M.invF 1 = 1 := by have h := M.invF_F (right_mem_Icc.mpr M.ha1.le); rwa [M.hF_1] at h
    calc M.invF (1 - 2 * qa) < M.invF 1 :=
          M.invF_strictMonoOn ⟨by linarith [hb.1, hy_v2_gt, hy_v2_lt], hy_va_lt.le⟩
            (right_mem_Icc.mpr zero_le_one) hy_va_lt
      _ = 1 := h1
  have hα_1 : α < 1 := lt_trans hα_w hws.1.2
  have ha_v2 : M.a < v₂ := lt_trans hws.1.1 hw_v2
  have hv2_1 : v₂ < 1 := lt_trans hv2_va hva_1
  have ha_va : M.a < va := lt_trans ha_v2 hv2_va
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hqFw : q + M.F w = A := hb.2.2.2.2.2.2.2.2
  have hFw_eq : M.F w = 1 - 2 * q := hb.2.2.2.2.2.2.2.1
  have hqa_eq : qa = q - ε := rfl
  have hden_pos : 0 < (1 - qa) ^ (M.n - 1) - A ^ (M.n - 1) := by
    have hlt : A < 1 - qa := by dsimp [A, qa]; unfold slackA slackQa; linarith
    linarith [pow_lt_pow_left₀ hlt hApos.le M.n_sub_one_ne_zero]
  have hFc_v2va : ContinuousOn (fun v => (qa + M.F v) ^ (M.n - 1)) (Icc v₂ va) :=
    (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc ha_v2.le hva_1.le))).pow _
  have hint_pos : 0 < ∫ v in v₂..va, ((qa + M.F v) ^ (M.n - 1) - A ^ (M.n - 1)) := by
    apply intervalIntegral.integral_pos hv2_va (hFc_v2va.sub continuousOn_const)
    · intro v hv
      have hFv : M.F v₂ ≤ M.F v :=
        M.F_strictMonoOn.monotoneOn ⟨ha_v2.le, hv2_1.le⟩ ⟨le_trans ha_v2.le hv.1.le, le_trans hv.2 hva_1.le⟩ hv.1.le
      have hge : A ≤ qa + M.F v := by linarith [hqa_eq, hFv, hFv2, hqFw]
      simp only [Pi.sub_apply]; linarith [pow_le_pow_left₀ hApos.le hge (M.n - 1)]
    · refine ⟨(v₂ + va) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hFv : M.F v₂ < M.F ((v₂ + va) / 2) :=
        M.F_strictMonoOn ⟨ha_v2.le, hv2_1.le⟩ ⟨by linarith [ha_v2, hv2_va], by linarith [hv2_va, hva_1]⟩ (by linarith)
      have hgt : A < qa + M.F ((v₂ + va) / 2) := by linarith [hqa_eq, hFv, hFv2, hqFw]
      simp only [Pi.sub_apply]; linarith [pow_lt_pow_left₀ hgt hApos.le M.n_sub_one_ne_zero]
  have hint_lt : ∫ v in v₂..va, ((qa + M.F v) ^ (M.n - 1) - A ^ (M.n - 1)) <
      (va - v₂) * ((1 - qa) ^ (M.n - 1) - A ^ (M.n - 1)) := by
    have hsub : 0 < ∫ v in v₂..va, ((1 - qa) ^ (M.n - 1) - (qa + M.F v) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_pos hv2_va (continuousOn_const.sub hFc_v2va)
      · intro v hv
        have hFv : M.F v ≤ M.F va :=
          M.F_strictMonoOn.monotoneOn ⟨le_trans ha_v2.le hv.1.le, le_trans hv.2 hva_1.le⟩ ⟨ha_va.le, hva_1.le⟩ hv.2
        have hle : qa + M.F v ≤ 1 - qa := by linarith [hqa_eq, hFv, hFva, hFw_eq]
        have hnn : 0 ≤ qa + M.F v := by
          have := (M.F_mem_Icc ⟨le_trans ha_v2.le hv.1.le, le_trans hv.2 hva_1.le⟩).1; linarith
        simp only [Pi.sub_apply]; linarith [pow_le_pow_left₀ hnn hle (M.n - 1)]
      · refine ⟨(v₂ + va) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hFv : M.F ((v₂ + va) / 2) < M.F va :=
          M.F_strictMonoOn ⟨by linarith [ha_v2, hv2_va], by linarith [hv2_va, hva_1]⟩ ⟨ha_va.le, hva_1.le⟩ (by linarith)
        have hlt : qa + M.F ((v₂ + va) / 2) < 1 - qa := by linarith [hqa_eq, hFv, hFva, hFw_eq]
        have hnn : 0 ≤ qa + M.F ((v₂ + va) / 2) := by
          have := (M.F_mem_Icc (v := (v₂ + va) / 2) ⟨by linarith [ha_v2, hv2_va], by linarith [hv2_va, hva_1]⟩).1
          linarith [hqa0]
        simp only [Pi.sub_apply]; linarith [pow_lt_pow_left₀ hlt hnn M.n_sub_one_ne_zero]
    have hi1 : IntervalIntegrable (fun v => (qa + M.F v) ^ (M.n - 1)) volume v₂ va :=
      (hFc_v2va.mono (by rw [uIcc_of_le hv2_va.le])).intervalIntegrable
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi1, intervalIntegral.integral_const, smul_eq_mul] at hsub
    rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have hv2_β : v₂ < β := by dsimp [β]; unfold slackBeta; linarith [(div_lt_iff₀ hden_pos).mpr hint_lt]
  have hβ_va : β < va := by dsimp [β]; unfold slackBeta; linarith [div_pos hint_pos hden_pos]
  have hβ_bal : (β - v₂) * A ^ (M.n - 1) + (va - β) * (1 - qa) ^ (M.n - 1) =
      ∫ v in v₂..va, (qa + M.F v) ^ (M.n - 1) := by
    have h1 : (va - β) * ((1 - qa) ^ (M.n - 1) - A ^ (M.n - 1)) =
        ∫ v in v₂..va, ((qa + M.F v) ^ (M.n - 1) - A ^ (M.n - 1)) := by
      dsimp [β]; unfold slackBeta; rw [sub_sub_cancel, div_mul_cancel₀ _ hden_pos.ne']
    have hi1 : IntervalIntegrable (fun v => (qa + M.F v) ^ (M.n - 1)) volume v₂ va :=
      (hFc_v2va.mono (by rw [uIcc_of_le hv2_va.le])).intervalIntegrable
    rw [intervalIntegral.integral_sub hi1 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hq0 : 0 < q := hb.2.2.1
  have hqpow_pos : 0 < q ^ (M.n - 1) := pow_pos hq0 _
  have hFc_αw : ContinuousOn (fun v => (q + M.F v) ^ (M.n - 1)) (Icc α w) :=
    (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc ha_α.le hws.1.2.le))).pow _
  have hr1_int_pos : 0 < ∫ v in α..w, (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) := by
    apply intervalIntegral.integral_pos hα_w (continuousOn_const.sub hFc_αw)
    · intro v hv
      have hFv : M.F v ≤ M.F w :=
        M.F_strictMonoOn.monotoneOn ⟨le_trans ha_α.le hv.1.le, le_trans hv.2 hws.1.2.le⟩ (Ioo_subset_Icc_self hws.1) hv.2
      have hnn : 0 ≤ q + M.F v := by
        have := (M.F_mem_Icc ⟨le_trans ha_α.le hv.1.le, le_trans hv.2 hws.1.2.le⟩).1; linarith [hq0]
      simp only [Pi.sub_apply]
      linarith [pow_le_pow_left₀ hnn (by linarith [hFv, hqFw] : q + M.F v ≤ A) (M.n - 1)]
    · refine ⟨(α + w) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      have hFv : M.F ((α + w) / 2) < M.F w :=
        M.F_strictMonoOn ⟨by linarith [ha_α, hα_w], by linarith [hα_w, hws.1.2]⟩ (Ioo_subset_Icc_self hws.1) (by linarith)
      have hnn : 0 ≤ q + M.F ((α + w) / 2) := by
        have := (M.F_mem_Icc (v := (α + w) / 2) ⟨by linarith [ha_α, hα_w], by linarith [hα_w, hws.1.2]⟩).1
        linarith [hq0]
      simp only [Pi.sub_apply]
      linarith [pow_lt_pow_left₀ (by linarith [hFv, hqFw] : q + M.F ((α + w) / 2) < A) hnn M.n_sub_one_ne_zero]
  have hr1_gt : ρ₁ < r₁ := by dsimp [r₁]; unfold slackR1; linarith [div_pos hr1_int_pos hqpow_pos]
  have hr1_lt : r₁ < ρ₂ := by
    set fmin := M.exists_f_min.choose
    have hfmin : 0 < fmin := M.exists_f_min.choose_spec.1
    have hflo := M.exists_f_min.choose_spec.2
    obtain ⟨_, _, hfhi⟩ := M.exists_f_max
    have hlip := (M.F_lipschitz_bounds ⟨ha_α.le, hα_1.le⟩ (Ioo_subset_Icc_self hws.1) hα_w.le hflo hfhi).1
    rw [hFα] at hlip
    have hwα_le : w - α ≤ δ / fmin := (le_div_iff₀ hfmin).mpr (by linarith)
    have hint_le : ∫ v in α..w, (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) ≤ w - α := by
      have hc : ∫ _ in α..w, (1 : ℝ) ∂volume = w - α := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [← hc]
      apply intervalIntegral.integral_mono_on hα_w.le
        ((continuousOn_const.sub hFc_αw).mono (by rw [uIcc_of_le hα_w.le])).intervalIntegrable
        intervalIntegrable_const
      intro v hv
      have hnn : 0 ≤ (q + M.F v) ^ (M.n - 1) :=
        pow_nonneg (by have := (M.F_mem_Icc ⟨le_trans ha_α.le hv.1, le_trans hv.2 hws.1.2.le⟩).1; linarith [hq0]) _
      have hA1 : A ^ (M.n - 1) ≤ 1 := pow_le_one₀ hApos.le hb.2.2.2.2.2.1.le
      simp only [Pi.sub_apply]; linarith
    have hε_r : ε < (fmin * (ρ₂ - ρ₁) * q ^ (M.n - 1)) / 4 :=
      lt_of_lt_of_le hεm (by unfold slackEpsMax; simp only [hρ1_0, hρ12, hρ2_a, and_self, ↓reduceDIte]; exact min_le_right _ _)
    have hdiff_lt : (∫ v in α..w, (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1))) / q ^ (M.n - 1) < ρ₂ - ρ₁ := by
      rw [div_lt_iff₀ hqpow_pos]
      have hδ_lt : δ < 2 * ε := hδ.1.2
      have h1 : δ / fmin < (2 * ε) / fmin := div_lt_div_of_pos_right hδ_lt hfmin
      have h2 : (2 * ε) / fmin < (ρ₂ - ρ₁) * q ^ (M.n - 1) := by
        rw [div_lt_iff₀ hfmin]
        have hcomm : (ρ₂ - ρ₁) * q ^ (M.n - 1) * fmin = fmin * (ρ₂ - ρ₁) * q ^ (M.n - 1) := by ring
        linarith
      linarith
    dsimp [r₁]; unfold slackR1; linarith
  have hr1_bal : (r₁ - ρ₁) * q ^ (M.n - 1) =
      ∫ v in α..w, (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) := by
    dsimp [r₁]; unfold slackR1; rw [add_sub_cancel_left, div_mul_cancel₀ _ hqpow_pos.ne']
  exact ⟨hr1_gt, hr1_lt, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hva_1, hqa0, hqaq,
    hFα, hFv2, hFva, hδ.2.1, hr1_bal, hβ_bal⟩

/-- Exact `effDist` for `slackDevVisit`. -/
private lemma slackDev_effDist (M : Market) (hm : M.m = 2) {ρ₁ ρ₂ ε : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a)
    (hε0 : 0 < ε) (hεm : ε < slackEpsMax M ρ₁ ρ₂)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let θ := slackDevVisit M ρ₁ ρ₂ ε
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    let qa := slackQa M ρ₁ ρ₂ ε
    let v₂ := slackV2 M ρ₁ ρ₂ ε
    let va := slackVa M ρ₁ ρ₂ ε
    effDist M θ (seller0 M) v =
      (if v ≤ v₂ then q + M.F v else if v ≤ va then 1 - qa else br_Ah M v) ∧
    ∀ j : Fin M.m, j ≠ seller0 M →
      effDist M θ j v =
        (if v ≤ v₂ then A else if v ≤ va then qa + M.F v else br_Ah M v) := by
  have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε0 hεm
  rcases hc with ⟨_, _, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hva_1, _, _, _, hFv2, hFva, _, _, _⟩
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  set θ := slackDevVisit M ρ₁ ρ₂ ε
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set qa := slackQa M ρ₁ ρ₂ ε
  set v₂ := slackV2 M ρ₁ ρ₂ ε
  set va := slackVa M ρ₁ ρ₂ ε
  have hv2_va : v₂ < va := lt_trans hv2_β hβ_va
  have hv2_0 : 0 ≤ v₂ := by linarith [M.ha0]
  have hA_va : br_Ah M va = 1 - qa := by
    unfold br_Ah; dsimp [qa]; unfold slackQa; linarith [hFva, hb.2.2.2.2.2.2.2.1]
  have hθ_eq : ∀ x, θ.θ (seller0 M) x = if x ≤ v₂ then 1 else if x < va then 0 else 1 / 2 := fun x => by
    dsimp [θ]; unfold slackDevVisit; rw [br_visit_seller0]
  have hθj_eq : ∀ j : Fin M.m, j ≠ seller0 M → ∀ x,
      θ.θ j x = 1 - (if x ≤ v₂ then 1 else if x < va then 0 else 1 / 2) := fun j hj x => by
    dsimp [θ]; unfold slackDevVisit; rw [br_visit_rival M hm _ _ _ _ hj]
  have htop : ∀ x ∈ Icc va 1,
      effDist M θ (seller0 M) x = br_Ah M x ∧
      ∀ j : Fin M.m, j ≠ seller0 M → effDist M θ j x = br_Ah M x := by
    intro x hx
    refine ⟨?_, fun j hj => ?_⟩
    · rw [br_effDist_sub_zero M θ (seller0 M) (by linarith [hv2_0, hv2_va, hx.1]) hx.2 le_rfl (c := 1 / 2)
        (fun t ht => by
          rw [hθ_eq, ite_eq_right (not_le.mpr (by linarith [hv2_va, hx.1, ht.1] : v₂ < t)),
            ite_eq_right (not_lt.mpr (le_trans hx.1 ht.1.le))]),
        br_effDist_one, M.hF_1]; unfold br_Ah; ring
    · rw [br_effDist_sub_zero M θ j (by linarith [hv2_0, hv2_va, hx.1]) hx.2 le_rfl (c := 1 / 2)
        (fun t ht => by
          rw [hθj_eq j hj, ite_eq_right (not_le.mpr (by linarith [hv2_va, hx.1, ht.1] : v₂ < t)),
            ite_eq_right (not_lt.mpr (le_trans hx.1 ht.1.le))]; ring),
        br_effDist_one, M.hF_1]; unfold br_Ah; ring
  have hmid : ∀ x ∈ Icc v₂ va,
      effDist M θ (seller0 M) x = 1 - qa ∧
      ∀ j : Fin M.m, j ≠ seller0 M → effDist M θ j x = qa + M.F x := by
    intro x hx
    refine ⟨?_, fun j hj => ?_⟩
    · rw [br_effDist_sub_zero M θ (seller0 M) (by linarith [hv2_0, hx.1]) hx.2 hva_1.le (c := 0)
        (fun t ht => by rw [hθ_eq, ite_eq_right (not_le.mpr (lt_of_le_of_lt hx.1 ht.1)), ite_eq_left ht.2]),
        (htop va (left_mem_Icc.mpr hva_1.le)).1, hA_va]; ring
    · rw [br_effDist_sub_zero M θ j (by linarith [hv2_0, hx.1]) hx.2 hva_1.le (c := 1)
        (fun t ht => by rw [hθj_eq j hj, ite_eq_right (not_le.mpr (lt_of_le_of_lt hx.1 ht.1)), ite_eq_left ht.2]; ring),
        (htop va (left_mem_Icc.mpr hva_1.le)).2 j hj, hA_va, hFva]
      dsimp [qa]; unfold slackQa; linarith [hb.2.2.2.2.2.2.2.1]
  refine ⟨?_, fun j hj => ?_⟩
  · split_ifs with h1 h2
    · rw [br_effDist_sub_zero M θ (seller0 M) hv0 h1 (le_trans hv2_va.le hva_1.le) (c := 1)
        (fun t ht => by rw [hθ_eq, ite_eq_left ht.2.le]),
        (hmid v₂ (left_mem_Icc.mpr hv2_va.le)).1, hFv2]
      dsimp [qa]; unfold slackQa; linarith [hb.2.2.2.2.2.2.2.1]
    · push Not at h1; exact (hmid v ⟨h1.le, h2⟩).1
    · push Not at h1 h2; exact (htop v ⟨h2.le, hv1⟩).1
  · split_ifs with h1 h2
    · rw [br_effDist_sub_zero M θ j hv0 h1 (le_trans hv2_va.le hva_1.le) (c := 0)
        (fun t ht => by rw [hθj_eq j hj, ite_eq_left ht.2.le]; ring),
        (hmid v₂ (left_mem_Icc.mpr hv2_va.le)).2 j hj, hFv2]
      dsimp [qa, A]; unfold slackQa slackA; linarith [hb.2.2.2.2.2.2.2.1]
    · push Not at h1; exact (hmid v ⟨h1.le, h2⟩).2 j hj
    · push Not at h1 h2; exact (htop v ⟨h2.le, hv1⟩).2 j hj

/-- Exact `surplus` for `slackDevVisit` under `(slackDevMech, SPA ρ₂)`. -/
private lemma slackDev_surplus (M : Market) (hm : M.m = 2) {ρ₁ ρ₂ ε : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a)
    (hε0 : 0 < ε) (hεm : ε < slackEpsMax M ρ₁ ρ₂)
    {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let θ := slackDevVisit M ρ₁ ρ₂ ε
    let mech := slackDevMech M ρ₁ ρ₂ ε
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    let qa := slackQa M ρ₁ ρ₂ ε
    let α := slackAlpha M ρ₁ ρ₂ ε
    let v₂ := slackV2 M ρ₁ ρ₂ ε
    let β := slackBeta M ρ₁ ρ₂ ε
    let va := slackVa M ρ₁ ρ₂ ε
    let r₁ := slackR1 M ρ₁ ρ₂ ε
    surplus M mech (effDist M θ (seller0 M)) v =
      (if v ≤ r₁ then 0
       else if v ≤ α then ∫ u in r₁..v, (q + M.F u) ^ (M.n - 1)
       else if v ≤ β then (v - ρ₂) * A ^ (M.n - 1)
       else if v ≤ va then (β - ρ₂) * A ^ (M.n - 1) + (v - β) * (1 - qa) ^ (M.n - 1)
       else (v₂ - ρ₂) * A ^ (M.n - 1) + (∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1)) +
         ∫ u in va..v, br_Ah M u ^ (M.n - 1)) ∧
    ∀ j : Fin M.m, j ≠ seller0 M →
      surplus M (br_spa ρ₂) (effDist M θ j) v =
        (if v ≤ ρ₂ then 0
         else if v ≤ v₂ then (v - ρ₂) * A ^ (M.n - 1)
         else if v ≤ va then (v₂ - ρ₂) * A ^ (M.n - 1) + ∫ u in v₂..v, (qa + M.F u) ^ (M.n - 1)
         else (v₂ - ρ₂) * A ^ (M.n - 1) + (∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1)) +
           ∫ u in va..v, br_Ah M u ^ (M.n - 1)) := by
  have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε0 hεm
  rcases hc with ⟨hr1_gt, hr1_lt, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hva_1, _, _,
    hFα, hFv2, hFva, hpool, hr1_bal, hβ_bal⟩
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  set θ := slackDevVisit M ρ₁ ρ₂ ε
  set mech := slackDevMech M ρ₁ ρ₂ ε
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set δ := slackDelta M ρ₁ ρ₂ ε
  set qa := slackQa M ρ₁ ρ₂ ε
  set α := slackAlpha M ρ₁ ρ₂ ε
  set v₂ := slackV2 M ρ₁ ρ₂ ε
  set β := slackBeta M ρ₁ ρ₂ ε
  set va := slackVa M ρ₁ ρ₂ ε
  set r₁ := slackR1 M ρ₁ ρ₂ ε
  have hord_pool : 0 ≤ r₁ ∧ r₁ ≤ α ∧ α < β ∧ β ≤ 1 := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hF0_α : effDist M θ (seller0 M) α = A - δ := by
    rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith) (by linarith)).1,
      ite_eq_left (by linarith : α ≤ v₂), hFα]; linarith [hb.2.2.2.2.2.2.2.2]
  have hF0_β : effDist M θ (seller0 M) β = A + ε := by
    rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith) (by linarith)).1,
      ite_eq_right (not_le.mpr hv2_β), ite_eq_left hβ_va.le]
    dsimp [A, qa]; unfold slackA slackQa; ring
  have hpool_eq : poolAvg M.n (effDist M θ (seller0 M) α) (effDist M θ (seller0 M) β) = A ^ (M.n - 1) := by
    rw [hF0_α, hF0_β]; exact hpool
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hqFc : ContinuousOn (fun u => (q + M.F u) ^ (M.n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hqaFc : ContinuousOn (fun u => (qa + M.F u) ^ (M.n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hAc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1)) (Icc 0 1) := by
    unfold br_Ah; exact ((continuousOn_const.add hFc).div_const 2).pow _
  have hI_r1_α : ∫ u in r₁..α, (q + M.F u) ^ (M.n - 1) = (α - ρ₂) * A ^ (M.n - 1) := by
    have hbw : ∫ u in ρ₁..w, (q + M.F u) ^ (M.n - 1) = (w - ρ₂) * A ^ (M.n - 1) := by
      have h := hws.2; unfold br_cutoffPhi at h
      rw [← hb.2.2.2.2.2.2.1] at h; exact sub_eq_zero.mp h
    have hi1 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume ρ₁ r₁ :=
      (hqFc.mono (by rw [uIcc_of_le hr1_gt.le]; exact Icc_subset_Icc hρ1_0 (by linarith))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume r₁ α :=
      (hqFc.mono (by rw [uIcc_of_le (by linarith : r₁ ≤ α)]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have hi3 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume α w :=
      (hqFc.mono (by rw [uIcc_of_le hα_w.le]; exact Icc_subset_Icc (by linarith) hws.1.2.le)).intervalIntegrable
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hbelow : ∫ u in ρ₁..r₁, (q + M.F u) ^ (M.n - 1) = (r₁ - ρ₁) * q ^ (M.n - 1) := by
      rw [intervalIntegral_congr_Ioo hr1_gt.le (g := fun _ => q ^ (M.n - 1)) (fun u hu => by
        rw [M.hF_below u (by linarith [hu.2, hr1_lt, hρ2_a]), add_zero]),
        intervalIntegral.integral_const, smul_eq_mul]
    have htop_αw : ∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) =
        (w - α) * A ^ (M.n - 1) - ∫ u in α..w, (q + M.F u) ^ (M.n - 1) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi3,
        intervalIntegral.integral_const, smul_eq_mul]
    linarith [hbw, hsp1, hsp2, hbelow, hr1_bal, htop_αw]
  have hr1_0 : 0 ≤ r₁ := by linarith
  have hα_0 : 0 ≤ α := by linarith [M.ha0]
  have hα_1 : α ≤ 1 := by linarith [hws.1.2]
  have hv2_1 : v₂ ≤ 1 := by linarith
  have hβ_1 : β ≤ 1 := by linarith
  have hmech : mech = br_onePool r₁ α β := rfl
  have h0_r1 : IntervalIntegrable (alloc M mech (effDist M θ (seller0 M))) volume 0 r₁ ∧
      surplus M mech (effDist M θ (seller0 M)) r₁ = 0 := by
    have h := br_surplus_step M mech (effDist M θ (seller0 M)) hord_pool.1 (br_surplus_zero _ _ _).1
      (φ := fun _ => 0) continuousOn_const
      (fun u hu => by rw [hmech, br_alloc_onePool M hord_pool]; simp [hu.2])
    rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h
  have h0_α : IntervalIntegrable (alloc M mech (effDist M θ (seller0 M))) volume 0 α ∧
      surplus M mech (effDist M θ (seller0 M)) α = (α - ρ₂) * A ^ (M.n - 1) := by
    have h := br_surplus_step M mech (effDist M θ (seller0 M)) hord_pool.2.1 h0_r1.1
      (hqFc.mono (Icc_subset_Icc hord_pool.1 hα_1))
      (fun u hu => by
        rw [hmech, br_alloc_onePool M hord_pool]
        simp only [not_lt.mpr hu.1.le, not_lt.mpr hu.2.le, false_and, ↓reduceIte]
        rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hr1_0, hu.1]) (by linarith [hα_1, hu.2])).1,
          ite_eq_left (by linarith [hu.2, hα_w, hw_v2])])
    rw [h0_r1.2, zero_add, hI_r1_α] at h; exact h
  have h0_β : IntervalIntegrable (alloc M mech (effDist M θ (seller0 M))) volume 0 β ∧
      surplus M mech (effDist M θ (seller0 M)) β = (β - ρ₂) * A ^ (M.n - 1) := by
    have h := br_surplus_step M mech (effDist M θ (seller0 M)) hord_pool.2.2.1.le h0_α.1
      (φ := fun _ => A ^ (M.n - 1)) continuousOn_const
      (fun u hu => by
        rw [hmech, br_alloc_onePool M hord_pool]
        simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hu.1] : r₁ ≤ u), hu.1, hu.2, and_self, ↓reduceIte]; exact hpool_eq)
    rw [h0_α.2, intervalIntegral.integral_const, smul_eq_mul] at h
    exact ⟨h.1, by linarith [h.2]⟩
  have h0_va : IntervalIntegrable (alloc M mech (effDist M θ (seller0 M))) volume 0 va ∧
      surplus M mech (effDist M θ (seller0 M)) va =
        (v₂ - ρ₂) * A ^ (M.n - 1) + ∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1) := by
    have h := br_surplus_step M mech (effDist M θ (seller0 M)) hβ_va.le h0_β.1
      (φ := fun _ => (1 - qa) ^ (M.n - 1)) continuousOn_const
      (fun u hu => by
        rw [hmech, br_alloc_onePool M hord_pool]
        simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hu.1] : r₁ ≤ u), not_lt.mpr hu.1.le, and_false, ↓reduceIte]
        rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hα_0, hα_w, hw_v2, hv2_β, hu.1]) (by linarith [hva_1, hu.2])).1,
          ite_eq_right (not_le.mpr (lt_trans hv2_β hu.1)), ite_eq_left hu.2.le])
    rw [h0_β.2, intervalIntegral.integral_const, smul_eq_mul] at h
    exact ⟨h.1, by linarith [h.2, hβ_bal]⟩
  refine ⟨?_, fun j hj => ?_⟩
  · split_ifs with h1 h2 h3 h4
    · have h := br_surplus_step M mech (effDist M θ (seller0 M)) hv0 (br_surplus_zero _ _ _).1
        (φ := fun _ => 0) continuousOn_const
        (fun u hu => by rw [hmech, br_alloc_onePool M hord_pool]; simp [lt_of_lt_of_le hu.2 h1])
      rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h.2
    · push Not at h1
      have h := br_surplus_step M mech (effDist M θ (seller0 M)) h1.le h0_r1.1
        (hqFc.mono (Icc_subset_Icc hord_pool.1 hv1))
        (fun u hu => by
          rw [hmech, br_alloc_onePool M hord_pool]
          simp only [not_lt.mpr hu.1.le, not_lt.mpr (le_trans hu.2.le h2), false_and, ↓reduceIte]
          rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hr1_0, hu.1]) (by linarith [hv1, hu.2])).1,
            ite_eq_left (by linarith [hu.2, h2, hα_w, hw_v2])])
      rw [h0_r1.2, zero_add] at h; exact h.2
    · push Not at h1 h2
      have h := br_surplus_step M mech (effDist M θ (seller0 M)) h2.le h0_α.1
        (φ := fun _ => A ^ (M.n - 1)) continuousOn_const
        (fun u hu => by
          rw [hmech, br_alloc_onePool M hord_pool]
          simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hu.1] : r₁ ≤ u), hu.1, lt_of_lt_of_le hu.2 h3, and_self, ↓reduceIte]
          exact hpool_eq)
      rw [h0_α.2, intervalIntegral.integral_const, smul_eq_mul] at h; linarith [h.2]
    · push Not at h1 h2 h3
      have h := br_surplus_step M mech (effDist M θ (seller0 M)) h3.le h0_β.1
        (φ := fun _ => (1 - qa) ^ (M.n - 1)) continuousOn_const
        (fun u hu => by
          rw [hmech, br_alloc_onePool M hord_pool]
          simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hu.1] : r₁ ≤ u), not_lt.mpr hu.1.le, and_false, ↓reduceIte]
          rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hα_0, hα_w, hw_v2, hv2_β, hu.1]) (by linarith [hv1, hu.2])).1,
            ite_eq_right (not_le.mpr (lt_trans hv2_β hu.1)), ite_eq_left (le_trans hu.2.le h4)])
      rw [h0_β.2, intervalIntegral.integral_const, smul_eq_mul] at h; exact h.2
    · push Not at h1 h2 h3 h4
      have h := br_surplus_step M mech (effDist M θ (seller0 M)) h4.le h0_va.1
        (hAc.mono (Icc_subset_Icc (by linarith [hα_0, hα_w, hw_v2, hv2_β, hβ_va]) hv1))
        (fun u hu => by
          rw [hmech, br_alloc_onePool M hord_pool]
          have hu_gt_r1 : ¬u < r₁ := not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hu.1])
          have hu_ge_β : ¬u < β := not_lt.mpr (by linarith [hβ_va, hu.1])
          simp only [hu_gt_r1, hu_ge_β, and_false, ↓reduceIte]
          rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hα_0, hα_w, hw_v2, hv2_β, hβ_va, hu.1]) (by linarith [hv1, hu.2])).1,
            ite_eq_right (not_le.mpr (by linarith [hv2_β, hβ_va, hu.1])), ite_eq_right (not_le.mpr hu.1)])
      rw [h0_va.2] at h; exact h.2
  · have hρ2_0 : 0 ≤ ρ₂ := by linarith
    have hρ2_1 : ρ₂ ≤ 1 := by linarith [M.ha1]
    have hρ2_v2 : ρ₂ ≤ v₂ := by linarith [hρ2_a, hws.1.1, hw_v2]
    have h1_ρ2 : IntervalIntegrable (alloc M (br_spa ρ₂) (effDist M θ j)) volume 0 ρ₂ ∧
        surplus M (br_spa ρ₂) (effDist M θ j) ρ₂ = 0 := by
      have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) hρ2_0 (br_surplus_zero _ _ _).1
        (φ := fun _ => 0) continuousOn_const
        (fun u hu => by rw [br_alloc_spa M hρ2_0 hρ2_1]; simp [hu.2])
      rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h
    have h1_v2 : IntervalIntegrable (alloc M (br_spa ρ₂) (effDist M θ j)) volume 0 v₂ ∧
        surplus M (br_spa ρ₂) (effDist M θ j) v₂ = (v₂ - ρ₂) * A ^ (M.n - 1) := by
      have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) hρ2_v2 h1_ρ2.1
        (φ := fun _ => A ^ (M.n - 1)) continuousOn_const
        (fun u hu => by
          rw [br_alloc_spa M hρ2_0 hρ2_1, ite_eq_right (not_lt.mpr hu.1.le),
            (slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hρ2_0, hu.1]) (by linarith [hv2_1, hu.2])).2 j hj,
            ite_eq_left hu.2.le])
      rw [h1_ρ2.2, zero_add, intervalIntegral.integral_const, smul_eq_mul] at h; exact h
    have h1_va : IntervalIntegrable (alloc M (br_spa ρ₂) (effDist M θ j)) volume 0 va ∧
        surplus M (br_spa ρ₂) (effDist M θ j) va =
          (v₂ - ρ₂) * A ^ (M.n - 1) + ∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1) := by
      have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) (lt_trans hv2_β hβ_va).le h1_v2.1
        (hqaFc.mono (Icc_subset_Icc (by linarith [hρ2_0, hρ2_v2]) hva_1.le))
        (fun u hu => by
          rw [br_alloc_spa M hρ2_0 hρ2_1, ite_eq_right (not_lt.mpr (by linarith [hρ2_v2, hu.1])),
            (slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hρ2_0, hρ2_v2, hu.1]) (by linarith [hva_1, hu.2])).2 j hj,
            ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2.le])
      rw [h1_v2.2] at h; exact h
    split_ifs with h1 h2 h3
    · have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) hv0 (br_surplus_zero _ _ _).1
        (φ := fun _ => 0) continuousOn_const
        (fun u hu => by rw [br_alloc_spa M hρ2_0 hρ2_1]; simp [lt_of_lt_of_le hu.2 h1])
      rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h.2
    · push Not at h1
      have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) h1.le h1_ρ2.1
        (φ := fun _ => A ^ (M.n - 1)) continuousOn_const
        (fun u hu => by
          rw [br_alloc_spa M hρ2_0 hρ2_1, ite_eq_right (not_lt.mpr hu.1.le),
            (slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hρ2_0, hu.1]) (by linarith [hv1, hu.2])).2 j hj,
            ite_eq_left (le_trans hu.2.le h2)])
      rw [h1_ρ2.2, zero_add, intervalIntegral.integral_const, smul_eq_mul] at h; exact h.2
    · push Not at h1 h2
      have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) h2.le h1_v2.1
        (hqaFc.mono (Icc_subset_Icc (by linarith [hρ2_0, hρ2_v2]) hv1))
        (fun u hu => by
          rw [br_alloc_spa M hρ2_0 hρ2_1, ite_eq_right (not_lt.mpr (by linarith [hρ2_v2, hu.1])),
            (slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hρ2_0, hρ2_v2, hu.1]) (by linarith [hv1, hu.2])).2 j hj,
            ite_eq_right (not_le.mpr hu.1), ite_eq_left (le_trans hu.2.le h3)])
      rw [h1_v2.2] at h; exact h.2
    · push Not at h1 h2 h3
      have h := br_surplus_step M (br_spa ρ₂) (effDist M θ j) h3.le h1_va.1
        (hAc.mono (Icc_subset_Icc (by linarith [hρ2_0, hρ2_v2, hv2_β, hβ_va]) hv1))
        (fun u hu => by
          rw [br_alloc_spa M hρ2_0 hρ2_1, ite_eq_right (not_lt.mpr (by linarith [hρ2_v2, hv2_β, hβ_va, hu.1])),
            (slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith [hρ2_0, hρ2_v2, hv2_β, hβ_va, hu.1]) (by linarith [hv1, hu.2])).2 j hj,
            ite_eq_right (not_le.mpr (by linarith [hv2_β, hβ_va, hu.1])), ite_eq_right (not_le.mpr hu.1)])
      rw [h1_va.2] at h; exact h.2

/-- Sequential rationality (`IsSR`) of `slackDevVisit` under `(slackDevMech, SPA ρ₂)`. -/
private lemma slackDev_isSR (M : Market) (hm : M.m = 2) {ρ₁ ρ₂ ε : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a)
    (hε0 : 0 < ε) (hεm : ε < slackEpsMax M ρ₁ ρ₂) :
    IsSR M (fun j => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε
                     else SPA ρ₂ (by linarith) (by linarith [M.ha1]))
      (slackDevVisit M ρ₁ ρ₂ ε) := by
  have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε0 hεm
  rcases hc with ⟨hr1_gt, hr1_lt, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hva_1, hqa0, _,
    _, hFv2, hFva, _, hr1_bal, hβ_bal⟩
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set qa := slackQa M ρ₁ ρ₂ ε
  set α := slackAlpha M ρ₁ ρ₂ ε
  set v₂ := slackV2 M ρ₁ ρ₂ ε
  set β := slackBeta M ρ₁ ρ₂ ε
  set va := slackVa M ρ₁ ρ₂ ε
  set r₁ := slackR1 M ρ₁ ρ₂ ε
  have hρ2_0 : 0 ≤ ρ₂ := by linarith
  have hρ2_1 : ρ₂ ≤ 1 := by linarith [M.ha1]
  have hprof : (fun j : Fin M.m => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε else SPA ρ₂ hρ2_0 hρ2_1) =
      (fun j => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε else br_spa ρ₂) := by
    funext j; rw [br_spa_eq hρ2_0 hρ2_1]
  rw [hprof]
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hqFc : ContinuousOn (fun u => (q + M.F u) ^ (M.n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hqaFc : ContinuousOn (fun u => (qa + M.F u) ^ (M.n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hI_r1_α : ∫ u in r₁..α, (q + M.F u) ^ (M.n - 1) = (α - ρ₂) * A ^ (M.n - 1) := by
    have hbw : ∫ u in ρ₁..w, (q + M.F u) ^ (M.n - 1) = (w - ρ₂) * A ^ (M.n - 1) := by
      have h := hws.2; unfold br_cutoffPhi at h
      rw [← hb.2.2.2.2.2.2.1] at h; exact sub_eq_zero.mp h
    have hi1 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume ρ₁ r₁ :=
      (hqFc.mono (by rw [uIcc_of_le hr1_gt.le]; exact Icc_subset_Icc hρ1_0 (by linarith))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume r₁ α :=
      (hqFc.mono (by rw [uIcc_of_le (by linarith : r₁ ≤ α)]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have hi3 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume α w :=
      (hqFc.mono (by rw [uIcc_of_le hα_w.le]; exact Icc_subset_Icc (by linarith) hws.1.2.le)).intervalIntegrable
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hbelow : ∫ u in ρ₁..r₁, (q + M.F u) ^ (M.n - 1) = (r₁ - ρ₁) * q ^ (M.n - 1) := by
      rw [intervalIntegral_congr_Ioo hr1_gt.le (g := fun _ => q ^ (M.n - 1)) (fun u hu => by
        rw [M.hF_below u (by linarith [hu.2, hr1_lt, hρ2_a]), add_zero]),
        intervalIntegral.integral_const, smul_eq_mul]
    have htop : ∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) =
        (w - α) * A ^ (M.n - 1) - ∫ u in α..w, (q + M.F u) ^ (M.n - 1) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi3,
        intervalIntegral.integral_const, smul_eq_mul]
    linarith [hbw, hsp1, hsp2, hbelow, hr1_bal, htop]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
  have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
  have hsurp := slackDev_surplus M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv.2
  have hnot_r1 : ¬v ≤ r₁ := not_le.mpr (by linarith [hv.1, hr1_lt, hρ2_a])
  have hnot_ρ2 : ¬v ≤ ρ₂ := not_le.mpr (by linarith [hv.1, hρ2_a])
  have hqFw : q + M.F w = A := hb.2.2.2.2.2.2.2.2
  have hFw_eq : M.F w = 1 - 2 * q := hb.2.2.2.2.2.2.2.1
  by_cases hj : j = seller0 M
  · subst hj
    by_cases hk : k = seller0 M
    · subst hk; exact le_rfl
    · rw [duopoly_eq_rivalIdx hm hk]
      simp only [rivalIdx_ne_seller0 M, ↓reduceIte]
      rw [hsurp.1, hsurp.2 (rivalIdx M) (rivalIdx_ne_seller0 M)]
      rw [ite_eq_right hnot_r1, ite_eq_right hnot_ρ2]
      have hcase : v ≤ v₂ ∨ va ≤ v := by
        by_contra h; push Not at h
        have hθ : (slackDevVisit M ρ₁ ρ₂ ε).θ (seller0 M) v = 0 := by
          unfold slackDevVisit; rw [br_visit_seller0]
          rw [ite_eq_right (not_le.mpr h.1), ite_eq_left h.2]
        linarith
      rcases hcase with hv_v2 | hva_v
      · by_cases hvα : v ≤ α
        · rw [ite_eq_left hvα, ite_eq_left hv_v2]
          have hi1 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume r₁ v :=
            (hqFc.mono (by rw [uIcc_of_le (by linarith : r₁ ≤ v)]; exact Icc_subset_Icc (by linarith) hv.2)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume v α :=
            (hqFc.mono (by rw [uIcc_of_le hvα]; exact Icc_subset_Icc hv0 (by linarith))).intervalIntegrable
          have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hle : ∫ u in v..α, (q + M.F u) ^ (M.n - 1) ≤ (α - v) * A ^ (M.n - 1) := by
            have hc' : ∫ _ in v..α, A ^ (M.n - 1) ∂volume = (α - v) * A ^ (M.n - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [← hc']
            apply intervalIntegral.integral_mono_on hvα hi2 intervalIntegrable_const
            intro u hu
            have hFu : M.F u ≤ M.F w :=
              M.F_strictMonoOn.monotoneOn ⟨le_trans hv.1 hu.1, by linarith [hu.2]⟩ (Ioo_subset_Icc_self hws.1) (by linarith [hu.2])
            have hnn : 0 ≤ q + M.F u := by
              have := (M.F_mem_Icc ⟨le_trans hv.1 hu.1, by linarith [hu.2]⟩).1; linarith [hb.2.2.1]
            exact pow_le_pow_left₀ hnn (by linarith [hFu, hqFw]) _
          linarith [hsp, hI_r1_α, hle]
        · rw [ite_eq_right hvα, ite_eq_left (le_trans hv_v2 hv2_β.le), ite_eq_left hv_v2]
      · by_cases hveq : v = va
        · subst hveq
          rw [ite_eq_right (not_le.mpr (lt_trans hα_w (lt_trans hw_v2 (lt_trans hv2_β hβ_va)))),
            ite_eq_right (not_le.mpr hβ_va), ite_eq_left le_rfl,
            ite_eq_right (not_le.mpr (lt_trans hv2_β hβ_va)), ite_eq_left le_rfl]
          linarith [hβ_bal]
        · have hvgt : va < v := lt_of_le_of_ne hva_v (Ne.symm hveq)
          rw [ite_eq_right (not_le.mpr (by linarith : α < v)),
            ite_eq_right (not_le.mpr (by linarith : β < v)),
            ite_eq_right (not_le.mpr hvgt),
            ite_eq_right (not_le.mpr (by linarith : v₂ < v)),
            ite_eq_right (not_le.mpr hvgt)]
  · have hjr := duopoly_eq_rivalIdx hm hj; subst hjr
    by_cases hk : k = seller0 M
    · subst hk
      simp only [rivalIdx_ne_seller0 M, ↓reduceIte]
      rw [hsurp.1, hsurp.2 (rivalIdx M) (rivalIdx_ne_seller0 M)]
      rw [ite_eq_right hnot_r1, ite_eq_right hnot_ρ2]
      have hv_gt_v2 : v₂ < v := by
        by_contra hle; push Not at hle
        have hθ : (slackDevVisit M ρ₁ ρ₂ ε).θ (rivalIdx M) v = 0 := by
          unfold slackDevVisit; rw [br_visit_rival M hm _ _ _ _ (rivalIdx_ne_seller0 M)]
          rw [ite_eq_left hle]; ring
        linarith
      rw [ite_eq_right (not_le.mpr (by linarith : α < v)), ite_eq_right (not_le.mpr hv_gt_v2)]
      by_cases hvβ : v ≤ β
      · rw [ite_eq_left hvβ, ite_eq_left (le_trans hvβ hβ_va.le)]
        have hge : (v - v₂) * A ^ (M.n - 1) ≤ ∫ u in v₂..v, (qa + M.F u) ^ (M.n - 1) := by
          have hc' : ∫ _ in v₂..v, A ^ (M.n - 1) ∂volume = (v - v₂) * A ^ (M.n - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc']
          apply intervalIntegral.integral_mono_on hv_gt_v2.le intervalIntegrable_const
            ((hqaFc.mono (by rw [uIcc_of_le hv_gt_v2.le]; exact Icc_subset_Icc (by linarith) hv.2)).intervalIntegrable)
          intro u hu
          have hFu : M.F v₂ ≤ M.F u :=
            M.F_strictMonoOn.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith [hu.1], le_trans hu.2 hv.2⟩ hu.1
          exact pow_le_pow_left₀ hApos.le (by dsimp [qa]; unfold slackQa; linarith [hFu, hFv2, hqFw]) _
        linarith
      · push Not at hvβ
        by_cases hvva : v ≤ va
        · rw [ite_eq_right (not_le.mpr hvβ), ite_eq_left hvva, ite_eq_left hvva]
          have hi1 : IntervalIntegrable (fun u => (qa + M.F u) ^ (M.n - 1)) volume v₂ v :=
            (hqaFc.mono (by rw [uIcc_of_le hv_gt_v2.le]; exact Icc_subset_Icc (by linarith) hv.2)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun u => (qa + M.F u) ^ (M.n - 1)) volume v va :=
            (hqaFc.mono (by rw [uIcc_of_le hvva]; exact Icc_subset_Icc hv0 hva_1.le)).intervalIntegrable
          have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          have hle : ∫ u in v..va, (qa + M.F u) ^ (M.n - 1) ≤ (va - v) * (1 - qa) ^ (M.n - 1) := by
            have hc' : ∫ _ in v..va, (1 - qa) ^ (M.n - 1) ∂volume = (va - v) * (1 - qa) ^ (M.n - 1) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
            rw [← hc']
            apply intervalIntegral.integral_mono_on hvva hi2 intervalIntegrable_const
            intro u hu
            have hFu : M.F u ≤ M.F va :=
              M.F_strictMonoOn.monotoneOn ⟨le_trans hv.1 hu.1, by linarith [hu.2]⟩ ⟨by linarith, hva_1.le⟩ hu.2
            have hnn : 0 ≤ qa + M.F u := by
              have := (M.F_mem_Icc ⟨le_trans hv.1 hu.1, by linarith [hu.2]⟩).1; linarith
            exact pow_le_pow_left₀ hnn (by dsimp [qa]; unfold slackQa; linarith [hFu, hFva, hFw_eq]) _
          linarith [hsp, hβ_bal, hle]
        · rw [ite_eq_right (not_le.mpr hvβ), ite_eq_right hvva, ite_eq_right hvva]
    · rw [duopoly_eq_rivalIdx hm hk]

/-- Exact 4-piece revenue difference (ZERO IBP!) for the Section 4 straddling-pool deviation. -/
private lemma slackDev_revGain_eq (M : Market) (hm : M.m = 2) {ρ₁ ρ₂ ε : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a)
    (hε0 : 0 < ε) (hεm : ε < slackEpsMax M ρ₁ ρ₂) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    let qa := slackQa M ρ₁ ρ₂ ε
    let α := slackAlpha M ρ₁ ρ₂ ε
    let v₂ := slackV2 M ρ₁ ρ₂ ε
    let va := slackVa M ρ₁ ρ₂ ε
    sellerRev M (slackDevMech M ρ₁ ρ₂ ε) (slackDevVisit M ρ₁ ρ₂ ε) (seller0 M) -
      sellerRev M (SPA ρ₁ hρ1_0 (by linarith [M.ha1])) (asymBaseVisit M w) (seller0 M) =
    (M.n : ℝ) * (
      M.F α * (∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) +
      (∫ v in α..w, (v * (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) +
        ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) * M.f v) -
      (1 / 2 : ℝ) * (∫ v in w..va, (v * (br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) -
        ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) * M.f v) +
      qa * ((∫ u in w..v₂, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) +
        ∫ u in v₂..va, (br_Ah M u ^ (M.n - 1) - (qa + M.F u) ^ (M.n - 1)))) := by
  have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε0 hεm
  rcases hc with ⟨hr1_gt, hr1_lt, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hva_1, _, _,
    hFα, hFv2, hFva, hpool, hr1_bal, _⟩
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set δ := slackDelta M ρ₁ ρ₂ ε
  set qa := slackQa M ρ₁ ρ₂ ε
  set α := slackAlpha M ρ₁ ρ₂ ε
  set v₂ := slackV2 M ρ₁ ρ₂ ε
  set β := slackBeta M ρ₁ ρ₂ ε
  set va := slackVa M ρ₁ ρ₂ ε
  set r₁ := slackR1 M ρ₁ ρ₂ ε
  set θd := slackDevVisit M ρ₁ ρ₂ ε
  set θb := asymBaseVisit M w
  set mech := slackDevMech M ρ₁ ρ₂ ε
  have hρ1_1 : ρ₁ ≤ 1 := by linarith [M.ha1]
  have hord_pool : 0 ≤ r₁ ∧ r₁ ≤ α ∧ α < β ∧ β ≤ 1 := ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hv2_va : v₂ < va := lt_trans hv2_β hβ_va
  have hw_va : w < va := lt_trans hw_v2 hv2_va
  have hF0_α : effDist M θd (seller0 M) α = A - δ := by
    rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith) (by linarith)).1,
      ite_eq_left (by linarith : α ≤ v₂), hFα]; linarith [hb.2.2.2.2.2.2.2.2]
  have hF0_β : effDist M θd (seller0 M) β = A + ε := by
    rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm (by linarith) (by linarith)).1,
      ite_eq_right (not_le.mpr hv2_β), ite_eq_left hβ_va.le]
    dsimp [A, qa]; unfold slackA slackQa; ring
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hqFc : ContinuousOn (fun u => (q + M.F u) ^ (M.n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hqaFc : ContinuousOn (fun u => (qa + M.F u) ^ (M.n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hAc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1)) (Icc 0 1) := by
    unfold br_Ah; exact ((continuousOn_const.add hFc).div_const 2).pow _
  have hbw : ∫ u in ρ₁..w, (q + M.F u) ^ (M.n - 1) = (w - ρ₂) * A ^ (M.n - 1) := by
    have h := hws.2; unfold br_cutoffPhi at h
    rw [← hb.2.2.2.2.2.2.1] at h; exact sub_eq_zero.mp h
  let fd : ℝ → ℝ := fun v => payment M mech (effDist M θd (seller0 M)) v * θd.θ (seller0 M) v * M.f v
  let fb : ℝ → ℝ := fun v => payment M (br_spa ρ₁) (effDist M θb (seller0 M)) v * θb.θ (seller0 M) v * M.f v
  let P1 : ℝ := ∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))
  let g2 : ℝ → ℝ := fun v => (v * (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) +
    ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) * M.f v
  let g3 : ℝ → ℝ := fun v => (v * (br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) -
    ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) * M.f v
  let Δs_va : ℝ := (∫ u in w..v₂, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) +
    ∫ u in v₂..va, (br_Ah M u ^ (M.n - 1) - (qa + M.F u) ^ (M.n - 1))
  have hmech : mech = br_onePool r₁ α β := rfl
  have h1_eq : ∀ v ∈ Ioo M.a α, fd v - fb v = P1 * M.f v := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [M.ha0, hv.1]
    have hv1 : v ≤ 1 := by linarith [hv.2, hα_w, hws.1.2]
    have hθd : θd.θ (seller0 M) v = 1 := by
      dsimp [θd]; unfold slackDevVisit; rw [br_visit_seller0, ite_eq_left (by linarith [hv.2, hα_w, hw_v2] : v ≤ v₂)]
    have hθb : θb.θ (seller0 M) v = 1 := by
      dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_left (by linarith [hv.2, hα_w] : v ≤ w)]
    have had : alloc M mech (effDist M θd (seller0 M)) v = (q + M.F v) ^ (M.n - 1) := by
      rw [hmech, br_alloc_onePool M hord_pool]
      simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, hv.1] : r₁ ≤ v), not_lt.mpr hv.2.le, false_and, ↓reduceIte]
      rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv1).1, ite_eq_left (by linarith [hv.2, hα_w, hw_v2] : v ≤ v₂)]
    have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = (q + M.F v) ^ (M.n - 1) := by
      rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, hv.1] : ρ₁ ≤ v)),
        (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_left (by linarith [hv.2, hα_w] : v ≤ w)]; rfl
    have hsd := (slackDev_surplus M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv1).1
    have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
    rw [ite_eq_right (not_le.mpr (by linarith [hr1_lt, hρ2_a, hv.1] : r₁ < v)), ite_eq_left hv.2.le] at hsd
    rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, hv.1] : ρ₁ < v)), ite_eq_left (by linarith [hv.2, hα_w] : v ≤ w)] at hsb
    have hi1 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume ρ₁ r₁ :=
      (hqFc.mono (by rw [uIcc_of_le hr1_gt.le]; exact Icc_subset_Icc hρ1_0 (by linarith))).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume r₁ v :=
      (hqFc.mono (by rw [uIcc_of_le (by linarith [hr1_lt, hρ2_a, hv.1] : r₁ ≤ v)]; exact Icc_subset_Icc (by linarith) hv1)).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hbelow : ∫ u in ρ₁..r₁, (q + M.F u) ^ (M.n - 1) = (r₁ - ρ₁) * q ^ (M.n - 1) := by
      rw [intervalIntegral_congr_Ioo hr1_gt.le (g := fun _ => q ^ (M.n - 1)) (fun u hu => by
        rw [M.hF_below u (by linarith [hu.2, hr1_lt, hρ2_a]), add_zero]),
        intervalIntegral.integral_const, smul_eq_mul]
    dsimp [fd, fb, P1]; unfold payment
    rw [hθd, hθb, had, hab, hsd, hsb]
    have hq_def : (1 - M.F w) / 2 = q := rfl
    have hr1_def : slackR1 M ρ₁ ρ₂ ε = r₁ := rfl
    have hq_def2 : slackQw M ρ₁ ρ₂ = q := rfl
    rw [hq_def, hr1_def, hq_def2]
    have hsub : (∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) - ∫ u in r₁..v, (q + M.F u) ^ (M.n - 1) =
        ∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) := by linarith [hsp, hbelow, hr1_bal]
    have hlin : (v * (q + M.F v) ^ (M.n - 1) - ∫ u in r₁..v, (q + M.F u) ^ (M.n - 1)) * 1 * M.f v -
        (v * (q + M.F v) ^ (M.n - 1) - ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) * 1 * M.f v =
        ((∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) - ∫ u in r₁..v, (q + M.F u) ^ (M.n - 1)) * M.f v := by ring
    rw [hlin, hsub]
  have h2_eq : ∀ v ∈ Ioo α w, fd v - fb v = g2 v := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [M.ha0, ha_α, hv.1]
    have hv1 : v ≤ 1 := by linarith [hv.2, hws.1.2]
    have hθd : θd.θ (seller0 M) v = 1 := by
      dsimp [θd]; unfold slackDevVisit; rw [br_visit_seller0, ite_eq_left (by linarith [hv.2, hw_v2] : v ≤ v₂)]
    have hθb : θb.θ (seller0 M) v = 1 := by
      dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_left hv.2.le]
    have had : alloc M mech (effDist M θd (seller0 M)) v = A ^ (M.n - 1) := by
      rw [hmech, br_alloc_onePool M hord_pool]
      have hv_lt_β : v < β := lt_trans hv.2 (lt_trans hw_v2 hv2_β)
      simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hv.1] : r₁ ≤ v), hv.1, hv_lt_β, and_self, ↓reduceIte]
      rw [hF0_α, hF0_β]; exact hpool
    have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = (q + M.F v) ^ (M.n - 1) := by
      rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, ha_α, hv.1] : ρ₁ ≤ v)),
        (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_left hv.2.le]; rfl
    have hsd := (slackDev_surplus M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv1).1
    have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
    rw [ite_eq_right (not_le.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hv.1] : r₁ < v)),
      ite_eq_right (not_le.mpr hv.1), ite_eq_left (by linarith [hv.2, hw_v2, hv2_β] : v ≤ β)] at hsd
    rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, ha_α, hv.1] : ρ₁ < v)), ite_eq_left hv.2.le] at hsb
    have hi1 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume ρ₁ v :=
      (hqFc.mono (by rw [uIcc_of_le (by linarith [hρ12, hρ2_a, ha_α, hv.1] : ρ₁ ≤ v)]; exact Icc_subset_Icc hρ1_0 hv1)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => (q + M.F u) ^ (M.n - 1)) volume v w :=
      (hqFc.mono (by rw [uIcc_of_le hv.2.le]; exact Icc_subset_Icc hv0 hws.1.2.le)).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hsub : ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) =
        (w - v) * A ^ (M.n - 1) - ∫ u in v..w, (q + M.F u) ^ (M.n - 1) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hi2,
        intervalIntegral.integral_const, smul_eq_mul]
    dsimp [fd, fb, g2]; unfold payment
    rw [hθd, hθb, had, hab, hsd, hsb]
    have hq_def : (1 - M.F w) / 2 = q := rfl
    have hA_def : slackA M ρ₁ ρ₂ = A := rfl
    rw [hq_def, hA_def]
    have hpay : (v * A ^ (M.n - 1) - (v - ρ₂) * A ^ (M.n - 1)) * 1 -
        (v * (q + M.F v) ^ (M.n - 1) - ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) * 1 =
        v * (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) +
        ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) := by
      linarith [hbw, hsp, hsub]
    have : ((v * A ^ (M.n - 1) - (v - ρ₂) * A ^ (M.n - 1)) * 1 * M.f v -
        (v * (q + M.F v) ^ (M.n - 1) - ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) * 1 * M.f v) =
        ((v * A ^ (M.n - 1) - (v - ρ₂) * A ^ (M.n - 1)) * 1 -
        (v * (q + M.F v) ^ (M.n - 1) - ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) * 1) * M.f v := by ring
    rw [this, hpay]
  have h3a_eq : ∀ v ∈ Ioo w v₂, fd v - fb v = (1 / 2 : ℝ) * ρ₂ * A ^ (M.n - 1) * M.f v - (1 / 2 : ℝ) * g3 v := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [M.ha0, ha_α, hα_w, hv.1]
    have hv1 : v ≤ 1 := by linarith [hv.2, hv2_β, hβ_va, hva_1]
    have hθd : θd.θ (seller0 M) v = 1 := by
      dsimp [θd]; unfold slackDevVisit; rw [br_visit_seller0, ite_eq_left hv.2.le]
    have hθb : θb.θ (seller0 M) v = 1 / 2 := by
      dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_right (not_le.mpr hv.1)]
    have had : alloc M mech (effDist M θd (seller0 M)) v = A ^ (M.n - 1) := by
      rw [hmech, br_alloc_onePool M hord_pool]
      simp only [not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hv.1] : r₁ ≤ v),
        (by linarith [hα_w, hv.1] : α < v), lt_trans hv.2 hv2_β, and_self, ↓reduceIte]
      rw [hF0_α, hF0_β]; exact hpool
    have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = br_Ah M v ^ (M.n - 1) := by
      rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, ha_α, hα_w, hv.1] : ρ₁ ≤ v)),
        (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_right (not_le.mpr hv.1)]
    have hsd := (slackDev_surplus M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv1).1
    have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
    rw [ite_eq_right (not_le.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hv.1] : r₁ < v)),
      ite_eq_right (not_le.mpr (by linarith [hα_w, hv.1] : α < v)),
      ite_eq_left (le_trans hv.2.le hv2_β.le)] at hsd
    rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, ha_α, hα_w, hv.1] : ρ₁ < v)),
      ite_eq_right (not_le.mpr hv.1)] at hsb
    have hi : IntervalIntegrable (fun u => br_Ah M u ^ (M.n - 1)) volume w v :=
      (hAc.mono (by rw [uIcc_of_le hv.1.le]; exact Icc_subset_Icc (by linarith) hv1)).intervalIntegrable
    have hsub : ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) =
        (∫ u in w..v, br_Ah M u ^ (M.n - 1)) - (v - w) * A ^ (M.n - 1) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hq_def : (1 - M.F w) / 2 = q := rfl
    have hA_def : slackA M ρ₁ ρ₂ = A := rfl
    dsimp [fd, fb, g3]; unfold payment
    rw [hθd, hθb, had, hab, hsd, hsb, hq_def, hA_def, hbw, hsub]; ring
  have h3b_eq : ∀ v ∈ Ioo v₂ va, fd v - fb v = -(1 / 2 : ℝ) * ρ₂ * A ^ (M.n - 1) * M.f v - (1 / 2 : ℝ) * g3 v := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [M.ha0, ha_α, hα_w, hw_v2, hv.1]
    have hv1 : v ≤ 1 := by linarith [hv.2, hva_1]
    have hθd : θd.θ (seller0 M) v = 0 := by
      dsimp [θd]; unfold slackDevVisit; rw [br_visit_seller0, ite_eq_right (not_le.mpr hv.1), ite_eq_left hv.2]
    have hθb : θb.θ (seller0 M) v = 1 / 2 := by
      dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_right (not_le.mpr (lt_trans hw_v2 hv.1))]
    have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = br_Ah M v ^ (M.n - 1) := by
      rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, ha_α, hα_w, hw_v2, hv.1] : ρ₁ ≤ v)),
        (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_right (not_le.mpr (lt_trans hw_v2 hv.1))]
    have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
    rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, ha_α, hα_w, hw_v2, hv.1] : ρ₁ < v)),
      ite_eq_right (not_le.mpr (lt_trans hw_v2 hv.1))] at hsb
    have hi : IntervalIntegrable (fun u => br_Ah M u ^ (M.n - 1)) volume w v :=
      (hAc.mono (by rw [uIcc_of_le (lt_trans hw_v2 hv.1).le]; exact Icc_subset_Icc (by linarith) hv1)).intervalIntegrable
    have hsub : ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) =
        (∫ u in w..v, br_Ah M u ^ (M.n - 1)) - (v - w) * A ^ (M.n - 1) := by
      rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hq_def : (1 - M.F w) / 2 = q := rfl
    dsimp [fd, fb, g3]; unfold payment
    rw [hθd, hθb, hab, hsb, hq_def, hbw, hsub]; ring
  have h4_eq : ∀ v ∈ Ioo va 1, fd v - fb v = Δs_va * ((1 / 2 : ℝ) * M.f v) := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [M.ha0, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hv.1]
    have hv1 : v ≤ 1 := hv.2.le
    have hθd : θd.θ (seller0 M) v = 1 / 2 := by
      dsimp [θd]; unfold slackDevVisit
      rw [br_visit_seller0, ite_eq_right (not_le.mpr (lt_trans hv2_va hv.1)), ite_eq_right (not_lt.mpr hv.1.le)]
    have hθb : θb.θ (seller0 M) v = 1 / 2 := by
      dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_right (not_le.mpr (lt_trans hw_va hv.1))]
    have had : alloc M mech (effDist M θd (seller0 M)) v = br_Ah M v ^ (M.n - 1) := by
      rw [hmech, br_alloc_onePool M hord_pool]
      rw [ite_eq_right (not_lt.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hv.1] : r₁ ≤ v)),
        ite_eq_right (fun h => not_lt.mpr (by linarith [hβ_va, hv.1] : β ≤ v) h.2)]
      rw [(slackDev_effDist M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv1).1,
        ite_eq_right (not_le.mpr (lt_trans hv2_va hv.1)), ite_eq_right (not_le.mpr hv.1)]
    have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = br_Ah M v ^ (M.n - 1) := by
      rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hv.1] : ρ₁ ≤ v)),
        (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_right (not_le.mpr (lt_trans hw_va hv.1))]
    have hsd := (slackDev_surplus M hm hρ1_0 hρ12 hρ2_a hε0 hεm hv0 hv1).1
    have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
    rw [ite_eq_right (not_le.mpr (by linarith [hr1_lt, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hv.1] : r₁ < v)),
      ite_eq_right (not_le.mpr (by linarith [hα_w, hw_v2, hv2_β, hβ_va, hv.1] : α < v)),
      ite_eq_right (not_le.mpr (by linarith [hβ_va, hv.1] : β < v)),
      ite_eq_right (not_le.mpr hv.1)] at hsd
    rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, ha_α, hα_w, hw_v2, hv2_β, hβ_va, hv.1] : ρ₁ < v)),
      ite_eq_right (not_le.mpr (lt_trans hw_va hv.1))] at hsb
    have hi_wv2 : IntervalIntegrable (fun u => br_Ah M u ^ (M.n - 1)) volume w v₂ :=
      (hAc.mono (by rw [uIcc_of_le hw_v2.le]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have hi_v2va : IntervalIntegrable (fun u => br_Ah M u ^ (M.n - 1)) volume v₂ va :=
      (hAc.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc (by linarith) hva_1.le)).intervalIntegrable
    have hi_vav : IntervalIntegrable (fun u => br_Ah M u ^ (M.n - 1)) volume va v :=
      (hAc.mono (by rw [uIcc_of_le hv.1.le]; exact Icc_subset_Icc (by linarith) hv1)).intervalIntegrable
    have hi_qa : IntervalIntegrable (fun u => (qa + M.F u) ^ (M.n - 1)) volume v₂ va :=
      (hqaFc.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc (by linarith) hva_1.le)).intervalIntegrable
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals hi_wv2 hi_v2va
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hi_wv2.trans hi_v2va) hi_vav
    have hΔ1 : ∫ u in w..v₂, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) =
        (∫ u in w..v₂, br_Ah M u ^ (M.n - 1)) - (v₂ - w) * A ^ (M.n - 1) := by
      rw [intervalIntegral.integral_sub hi_wv2 intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
    have hΔ2 : ∫ u in v₂..va, (br_Ah M u ^ (M.n - 1) - (qa + M.F u) ^ (M.n - 1)) =
        (∫ u in v₂..va, br_Ah M u ^ (M.n - 1)) - ∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1) :=
      intervalIntegral.integral_sub hi_v2va hi_qa
    have hq_def : (1 - M.F w) / 2 = q := rfl
    have hA_def : slackA M ρ₁ ρ₂ = A := rfl
    have hv2_def : slackV2 M ρ₁ ρ₂ ε = v₂ := rfl
    have hva_def : slackVa M ρ₁ ρ₂ ε = va := rfl
    have hqa_def : slackQa M ρ₁ ρ₂ ε = qa := rfl
    dsimp [fd, fb, Δs_va]; unfold payment
    rw [hθd, hθb, had, hab, hsd, hsb, hq_def, hA_def, hv2_def, hva_def, hqa_def, hbw]
    have hs_diff : ((w - ρ₂) * A ^ (M.n - 1) + ∫ u in w..v, br_Ah M u ^ (M.n - 1)) -
        ((v₂ - ρ₂) * A ^ (M.n - 1) + (∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1)) +
          ∫ u in va..v, br_Ah M u ^ (M.n - 1)) =
        (∫ u in w..v₂, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) +
          ∫ u in v₂..va, (br_Ah M u ^ (M.n - 1) - (qa + M.F u) ^ (M.n - 1)) := by
      linarith [hsp1, hsp2, hΔ1, hΔ2]
    have hlin : (v * br_Ah M v ^ (M.n - 1) -
          ((v₂ - ρ₂) * A ^ (M.n - 1) + (∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1)) +
            ∫ u in va..v, br_Ah M u ^ (M.n - 1))) * (1 / 2) * M.f v -
        (v * br_Ah M v ^ (M.n - 1) -
          ((w - ρ₂) * A ^ (M.n - 1) + ∫ u in w..v, br_Ah M u ^ (M.n - 1))) * (1 / 2) * M.f v =
        (((w - ρ₂) * A ^ (M.n - 1) + ∫ u in w..v, br_Ah M u ^ (M.n - 1)) -
          ((v₂ - ρ₂) * A ^ (M.n - 1) + (∫ u in v₂..va, (qa + M.F u) ^ (M.n - 1)) +
            ∫ u in va..v, br_Ah M u ^ (M.n - 1))) * ((1 / 2) * M.f v) := by ring
    rw [hlin, hs_diff]
  have hcont_g2 : ContinuousOn g2 (Icc α w) := by
    have hdiffc : ContinuousOn (fun u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) (Icc α w) :=
      continuousOn_const.sub (hqFc.mono (Icc_subset_Icc (by linarith [M.ha0, ha_α]) hws.1.2.le))
    have hprim := continuousOn_primitive_Icc hα_w.le hdiffc
    have htail : ContinuousOn (fun v => ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) (Icc α w) :=
      ((continuousOn_const (c := ∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)))).sub hprim).congr (fun v hv => by
        have hi1 : IntervalIntegrable (fun u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) volume α v :=
          (hdiffc.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc le_rfl hv.2)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) volume v w :=
          (hdiffc.mono (by rw [uIcc_of_le hv.2]; exact Icc_subset_Icc hv.1 le_rfl)).intervalIntegrable
        simp only [Pi.sub_apply]
        linarith only [intervalIntegral.integral_add_adjacent_intervals hi1 hi2])
    exact ((continuousOn_id.mul hdiffc).add htail).mul (M.hf_cont.mono (Icc_subset_Icc ha_α.le hws.1.2.le))
  have hcont_g3 : ContinuousOn g3 (Icc w va) := by
    have hprim : ContinuousOn (fun v => ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) (Icc w va) :=
      continuousOn_primitive_Icc hw_va.le ((hAc.mono (Icc_subset_Icc (by linarith) hva_1.le)).sub continuousOn_const)
    exact ((continuousOn_id.mul ((hAc.mono (Icc_subset_Icc (by linarith) hva_1.le)).sub continuousOn_const)).sub hprim).mul
      (M.hf_cont.mono (Icc_subset_Icc hws.1.1.le hva_1.le))
  have hInt_b : IntervalIntegrable fb volume M.a 1 := by
    have hfb1 : IntervalIntegrable fb volume M.a w := by
      rw [intervalIntegrable_congr_Ioo hws.1.1.le (g := fun v =>
        (v * (q + M.F v) ^ (M.n - 1) - ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) * M.f v) (fun v hv => by
        have hv0 : 0 ≤ v := le_trans M.ha0 hv.1.le
        have hv1 : v ≤ 1 := le_trans hv.2.le hws.1.2.le
        dsimp [fb]; unfold payment
        have hθb : θb.θ (seller0 M) v = 1 := by dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_left hv.2.le]
        have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = (q + M.F v) ^ (M.n - 1) := by
          rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, hv.1] : ρ₁ ≤ v)),
            (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_left hv.2.le]; rfl
        have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
        rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, hv.1] : ρ₁ < v)), ite_eq_left hv.2.le] at hsb
        have hq_def : (1 - M.F w) / 2 = q := rfl
        rw [hθb, hab, hsb, hq_def, mul_one])]
      have hprim : ContinuousOn (fun v => ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) (Icc M.a w) :=
        (continuousOn_primitive_Icc (by linarith [hρ12, hρ2_a, hws.1.1] : ρ₁ ≤ w)
          (hqFc.mono (Icc_subset_Icc hρ1_0 hws.1.2.le))).mono (Icc_subset_Icc (by linarith [hρ12, hρ2_a]) le_rfl)
      have hc1 : ContinuousOn (fun v => (v * (q + M.F v) ^ (M.n - 1) - ∫ u in ρ₁..v, (q + M.F u) ^ (M.n - 1)) * M.f v) (Icc M.a w) :=
        ((continuousOn_id.mul (hqFc.mono (Icc_subset_Icc M.ha0 hws.1.2.le))).sub hprim).mul (M.hf_cont.mono (Icc_subset_Icc le_rfl hws.1.2.le))
      exact (hc1.mono (by rw [uIcc_of_le hws.1.1.le])).intervalIntegrable
    have hfb2 : IntervalIntegrable fb volume w 1 := by
      rw [intervalIntegrable_congr_Ioo hws.1.2.le (g := fun v =>
        (v * br_Ah M v ^ (M.n - 1) - ((w - ρ₂) * A ^ (M.n - 1) + ∫ u in w..v, br_Ah M u ^ (M.n - 1))) * (1 / 2) * M.f v) (fun v hv => by
        have hv0 : 0 ≤ v := le_trans M.ha0 (le_trans hws.1.1.le hv.1.le)
        have hv1 : v ≤ 1 := hv.2.le
        dsimp [fb]; unfold payment
        have hθb : θb.θ (seller0 M) v = 1 / 2 := by dsimp [θb]; unfold asymBaseVisit; rw [br_visit_seller0, ite_eq_right (not_le.mpr hv.1)]
        have hab : alloc M (br_spa ρ₁) (effDist M θb (seller0 M)) v = br_Ah M v ^ (M.n - 1) := by
          rw [br_alloc_spa M hρ1_0 hρ1_1, ite_eq_right (not_lt.mpr (by linarith [hρ12, hρ2_a, hws.1.1, hv.1] : ρ₁ ≤ v)),
            (br_effDist_asymBase M hm (by linarith [M.ha0, hws.1.1]) hws.1.2.le hv0 hv1).1, ite_eq_right (not_le.mpr hv.1)]
        have hsb := (br_surplus_asymBase M hm hρ1_0 hρ12 (lt_trans hρ2_a hws.1.1) hws.1.2.le hv0 hv1).1
        rw [ite_eq_right (not_le.mpr (by linarith [hρ12, hρ2_a, hws.1.1, hv.1] : ρ₁ < v)), ite_eq_right (not_le.mpr hv.1)] at hsb
        have hq_def : (1 - M.F w) / 2 = q := rfl
        rw [hθb, hab, hsb, hq_def, hbw])]
      have hprim : ContinuousOn (fun v => ∫ u in w..v, br_Ah M u ^ (M.n - 1)) (Icc w 1) :=
        continuousOn_primitive_Icc hws.1.2.le (hAc.mono (Icc_subset_Icc (by linarith [M.ha0, hws.1.1]) le_rfl))
      have hc2 : ContinuousOn (fun v => (v * br_Ah M v ^ (M.n - 1) - ((w - ρ₂) * A ^ (M.n - 1) + ∫ u in w..v, br_Ah M u ^ (M.n - 1))) * (1 / 2) * M.f v) (Icc w 1) :=
        (((continuousOn_id.mul (hAc.mono (Icc_subset_Icc (by linarith [M.ha0, hws.1.1]) le_rfl))).sub (continuousOn_const.add hprim)).mul continuousOn_const).mul
          (M.hf_cont.mono (Icc_subset_Icc hws.1.1.le le_rfl))
      exact (hc2.mono (by rw [uIcc_of_le hws.1.2.le])).intervalIntegrable
    exact hfb1.trans hfb2
  have hInt_diff : IntervalIntegrable (fun v => fd v - fb v) volume M.a 1 := by
    have hd1 : IntervalIntegrable (fun v => fd v - fb v) volume M.a α := by
      rw [intervalIntegrable_congr_Ioo ha_α.le h1_eq]
      exact ((continuousOn_const.mul (M.hf_cont.mono (Icc_subset_Icc le_rfl (by linarith [hα_w, hws.1.2] : α ≤ 1)))).mono
        (by rw [uIcc_of_le ha_α.le])).intervalIntegrable
    have hd2 : IntervalIntegrable (fun v => fd v - fb v) volume α w := by
      rw [intervalIntegrable_congr_Ioo hα_w.le h2_eq]
      exact (hcont_g2.mono (by rw [uIcc_of_le hα_w.le])).intervalIntegrable
    have hd3a : IntervalIntegrable (fun v => fd v - fb v) volume w v₂ := by
      rw [intervalIntegrable_congr_Ioo hw_v2.le h3a_eq]
      exact (((M.hf_cont.mono (by rw [uIcc_of_le hw_v2.le]; exact Icc_subset_Icc hws.1.1.le (by linarith))).intervalIntegrable).const_mul _).sub
        (((hcont_g3.mono (by rw [uIcc_of_le hw_v2.le]; exact Icc_subset_Icc le_rfl hv2_va.le)).intervalIntegrable).const_mul _)
    have hd3b : IntervalIntegrable (fun v => fd v - fb v) volume v₂ va := by
      rw [intervalIntegrable_congr_Ioo hv2_va.le h3b_eq]
      exact (((M.hf_cont.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc (by linarith) hva_1.le)).intervalIntegrable).const_mul _).sub
        (((hcont_g3.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc hw_v2.le le_rfl)).intervalIntegrable).const_mul _)
    have hd4 : IntervalIntegrable (fun v => fd v - fb v) volume va 1 := by
      rw [intervalIntegrable_congr_Ioo hva_1.le h4_eq]
      exact ((continuousOn_const.mul (continuousOn_const.mul (M.hf_cont.mono (Icc_subset_Icc (by linarith [ha_α, hα_w, hw_v2, hv2_β, hβ_va] : M.a ≤ va) le_rfl)))).mono
        (by rw [uIcc_of_le hva_1.le])).intervalIntegrable
    exact (((hd1.trans hd2).trans hd3a).trans hd3b).trans hd4
  have hInt_d : IntervalIntegrable fd volume M.a 1 :=
    (hInt_diff.add hInt_b).congr_ae (Filter.Eventually.of_forall fun v => by simp)
  have hsub_int : ∀ x y : ℝ, M.a ≤ x → x ≤ y → y ≤ 1 →
      IntervalIntegrable (fun v => fd v - fb v) volume x y := fun x y hx hxy hy =>
    hInt_diff.mono_set (by rw [uIcc_of_le hxy, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc hx hy)
  have hsplit_all : ∫ v in M.a..1, (fd v - fb v) =
      (∫ v in M.a..α, (fd v - fb v)) + (∫ v in α..w, (fd v - fb v)) +
      (∫ v in w..v₂, (fd v - fb v)) + (∫ v in v₂..va, (fd v - fb v)) +
      (∫ v in va..1, (fd v - fb v)) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int M.a α le_rfl ha_α.le (by linarith)) (hsub_int α w ha_α.le hα_w.le hws.1.2.le)
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int M.a w le_rfl hws.1.1.le hws.1.2.le) (hsub_int w v₂ hws.1.1.le hw_v2.le (by linarith))
    have s3 := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int M.a v₂ le_rfl (by linarith) (by linarith)) (hsub_int v₂ va (by linarith) hv2_va.le hva_1.le)
    have s4 := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int M.a va le_rfl (by linarith) hva_1.le) (hsub_int va 1 (by linarith) hva_1.le le_rfl)
    linarith
  have hI1 : ∫ v in M.a..α, (fd v - fb v) = M.F α * P1 := by
    rw [intervalIntegral_congr_Ioo ha_α.le h1_eq, intervalIntegral.integral_const_mul,
      ← M.F_sub_eq_integral le_rfl ha_α.le (by linarith), M.hF_a, sub_zero, mul_comm]
  have hI2 : ∫ v in α..w, (fd v - fb v) = ∫ v in α..w, g2 v := intervalIntegral_congr_Ioo hα_w.le h2_eq
  have hI3a : ∫ v in w..v₂, (fd v - fb v) =
      (1 / 2 : ℝ) * ρ₂ * A ^ (M.n - 1) * ε - (1 / 2 : ℝ) * ∫ v in w..v₂, g3 v := by
    rw [intervalIntegral_congr_Ioo hw_v2.le h3a_eq,
      intervalIntegral.integral_sub
        (((M.hf_cont.mono (by rw [uIcc_of_le hw_v2.le]; exact Icc_subset_Icc hws.1.1.le (by linarith))).intervalIntegrable).const_mul _)
        (((hcont_g3.mono (by rw [uIcc_of_le hw_v2.le]; exact Icc_subset_Icc le_rfl hv2_va.le)).intervalIntegrable).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← M.F_sub_eq_integral hws.1.1.le hw_v2.le (by linarith), hFv2]; ring
  have hI3b : ∫ v in v₂..va, (fd v - fb v) =
      -(1 / 2 : ℝ) * ρ₂ * A ^ (M.n - 1) * ε - (1 / 2 : ℝ) * ∫ v in v₂..va, g3 v := by
    rw [intervalIntegral_congr_Ioo hv2_va.le h3b_eq,
      intervalIntegral.integral_sub
        (((M.hf_cont.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc (by linarith) hva_1.le)).intervalIntegrable).const_mul _)
        (((hcont_g3.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc hw_v2.le le_rfl)).intervalIntegrable).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ← M.F_sub_eq_integral (by linarith) hv2_va.le hva_1.le, hFva, hFv2]; ring
  have hI3_merge : (∫ v in w..v₂, g3 v) + (∫ v in v₂..va, g3 v) = ∫ v in w..va, g3 v :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hcont_g3.mono (by rw [uIcc_of_le hw_v2.le]; exact Icc_subset_Icc le_rfl hv2_va.le)).intervalIntegrable)
      ((hcont_g3.mono (by rw [uIcc_of_le hv2_va.le]; exact Icc_subset_Icc hw_v2.le le_rfl)).intervalIntegrable)
  have hI4 : ∫ v in va..1, (fd v - fb v) = qa * Δs_va := by
    rw [intervalIntegral_congr_Ioo hva_1.le h4_eq]
    rw [show (fun v => Δs_va * ((1 / 2 : ℝ) * M.f v)) = (fun v => (Δs_va * (1 / 2 : ℝ)) * M.f v) by ext v; ring,
      intervalIntegral.integral_const_mul, ← M.F_sub_eq_integral (by linarith) hva_1.le le_rfl, M.hF_1, hFva]
    have hq_eq : (1 / 2 : ℝ) * (1 - (M.F w + 2 * ε)) = qa := by
      dsimp [qa]; unfold slackQa; linarith [hb.2.2.2.2.2.2.2.1]
    calc Δs_va * (1 / 2) * (1 - (M.F w + 2 * ε)) = Δs_va * ((1 / 2) * (1 - (M.F w + 2 * ε))) := by ring
      _ = Δs_va * qa := by rw [hq_eq]
      _ = qa * Δs_va := mul_comm _ _
  dsimp only
  unfold sellerRev
  rw [← br_spa_eq hρ1_0 hρ1_1, ← mul_sub, ← intervalIntegral.integral_sub hInt_d hInt_b]
  change (M.n : ℝ) * ∫ v in M.a..1, (fd v - fb v) = _
  rw [hsplit_all, hI1, hI2, hI3a, hI3b, hI4]
  congr 1
  dsimp [P1, g2, g3, Δs_va] at hI3_merge ⊢
  linarith only [hI3_merge]

/-- Exact FTC identity `∫_x^y (M.F v - c) * M.f v dv = ((M.F y - c)² - (M.F x - c)²) / 2`. -/
private lemma integral_F_sub_mul_f (M : Market) {x y : ℝ} (c : ℝ)
    (hxa : M.a ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1) :
    ∫ v in x..y, (M.F v - c) * M.f v = ((M.F y - c) ^ 2 - (M.F x - c) ^ 2) / 2 := by
  have hcont : ContinuousOn (fun v => (M.F v - c) * M.f v) (Icc x y) :=
    ((M.F_continuousOn.mono (Icc_subset_Icc hxa hy1)).sub continuousOn_const).mul
      (M.hf_cont.mono (Icc_subset_Icc hxa hy1))
  have hderiv : ∀ v ∈ Ioo x y, HasDerivAt (fun u => (M.F u - c) ^ 2 / 2) ((M.F v - c) * M.f v) v := by
    intro v hv
    have hdF := M.hF_deriv_open v ⟨lt_of_le_of_lt hxa hv.1, lt_of_lt_of_le hv.2 hy1⟩
    have h1 := ((hdF.sub_const c).pow 2).div_const 2
    convert h1 using 1; ring
  have hcont_anti : ContinuousOn (fun u => (M.F u - c) ^ 2 / 2) (Icc x y) :=
    (((M.F_continuousOn.mono (Icc_subset_Icc hxa hy1)).sub continuousOn_const).pow 2).div_const 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy hcont_anti hderiv
    (hcont.mono (by rw [uIcc_of_le hxy])).intervalIntegrable
  rw [hftc]; ring

/-- Helper: bounds on `∫_x^y lin u du` when `f` stays inside `[fw - η_f, fw + η_f]`. -/
private lemma quad_F_lin_bounds (M : Market) {x y fw η_f : ℝ} (b_right : Bool)
    (hxa : M.a ≤ x) (hxy : x ≤ y) (hy1 : y ≤ 1)
    (hηf : 0 < η_f) (hf_lo : 0 < fw - η_f)
    (hfn : ∀ u ∈ Icc x y, fw - η_f ≤ M.f u ∧ M.f u ≤ fw + η_f) :
    let lin : ℝ → ℝ := fun u => if b_right then M.F y - M.F u else M.F u - M.F x
    ContinuousOn lin (Icc x y) ∧
    (((M.F y - M.F x) ^ 2 / 2) / (fw + η_f) ≤ ∫ u in x..y, lin u ∧
     ∫ u in x..y, lin u ≤ ((M.F y - M.F x) ^ 2 / 2) / (fw - η_f)) := by
  have hFc_xy : ContinuousOn M.F (Icc x y) := M.F_continuousOn.mono (Icc_subset_Icc hxa hy1)
  have hlin_c : ContinuousOn (fun u => if b_right then M.F y - M.F u else M.F u - M.F x) (Icc x y) := by
    cases b_right
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFc_xy.sub continuousOn_const
    · simp only [↓reduceIte]; exact continuousOn_const.sub hFc_xy
  have hlin_nn : ∀ u ∈ Icc x y, 0 ≤ (if b_right then M.F y - M.F u else M.F u - M.F x) := fun u hu => by
    cases b_right
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sub_nonneg.mpr (M.F_strictMonoOn.monotoneOn ⟨hxa, le_trans hxy hy1⟩ ⟨le_trans hxa hu.1, le_trans hu.2 hy1⟩ hu.1)
    · simp only [↓reduceIte]
      exact sub_nonneg.mpr (M.F_strictMonoOn.monotoneOn ⟨le_trans hxa hu.1, le_trans hu.2 hy1⟩ ⟨le_trans hxa hxy, hy1⟩ hu.2)
  have hI_lin_f : ∫ u in x..y, (if b_right then M.F y - M.F u else M.F u - M.F x) * M.f u = (M.F y - M.F x) ^ 2 / 2 := by
    cases b_right
    · simpa using integral_F_sub_mul_f M (M.F x) hxa hxy hy1
    · have h := integral_F_sub_mul_f M (M.F y) hxa hxy hy1
      have hneg : ∫ u in x..y, (M.F y - M.F u) * M.f u = -(∫ u in x..y, (M.F u - M.F y) * M.f u) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext u; ring
      simpa only [↓reduceIte] using (by rw [hneg, h]; ring : ∫ u in x..y, (M.F y - M.F u) * M.f u = (M.F y - M.F x) ^ 2 / 2)
  have hi1 : IntervalIntegrable (fun u => if b_right then M.F y - M.F u else M.F u - M.F x) volume x y :=
    (hlin_c.mono (by rw [uIcc_of_le hxy])).intervalIntegrable
  have hi2 : IntervalIntegrable (fun u => (if b_right then M.F y - M.F u else M.F u - M.F x) * M.f u) volume x y :=
    ((hlin_c.mul (M.hf_cont.mono (Icc_subset_Icc hxa hy1))).mono (by rw [uIcc_of_le hxy])).intervalIntegrable
  have hfw_pos : 0 < fw + η_f := by linarith
  refine ⟨hlin_c, ?_, ?_⟩
  · rw [div_le_iff₀ hfw_pos, ← hI_lin_f, mul_comm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hxy hi2 (hi1.const_mul _)
      (fun u hu => by rw [mul_comm (fw + η_f)]; exact mul_le_mul_of_nonneg_left (hfn u hu).2 (hlin_nn u hu))
  · rw [le_div_iff₀ hf_lo, ← hI_lin_f, mul_comm, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hxy (hi1.const_mul _) hi2
      (fun u hu => by rw [mul_comm (fw - η_f)]; exact mul_le_mul_of_nonneg_left (hfn u hu).1 (hlin_nn u hu))

/-- Reusable quadratic limit for `dv`-integrals of linearized CDF gaps near `w ∈ (M.a, 1)`.
Covers both left-anchored (`b_right = false`: `M.F u - M.F (x ε)`) and right-anchored
(`b_right = true`: `M.F (y ε) - M.F u`) integrands. -/
private lemma quad_F_dv_tendsto (M : Market) {w c L C : ℝ} (hw : w ∈ Ioo M.a 1)
    (hc : 0 < c) (hL : 0 < L) (hC : 0 ≤ C) (b_right : Bool)
    {x y : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}
    (hx_lim : Tendsto x (𝓝[>] 0) (nhds w)) (hy_lim : Tendsto y (𝓝[>] 0) (nhds w))
    (hF_lim : Tendsto (fun ε => (M.F (y ε) - M.F (x ε)) / ε) (𝓝[>] 0) (nhds L))
    (hdom : ∀ᶠ ε in 𝓝[>] 0, M.a ≤ x ε ∧ x ε ≤ y ε ∧ y ε ≤ 1 ∧ ContinuousOn (φ ε) (Icc (x ε) (y ε)))
    (happrox : ∀ᶠ ε in 𝓝[>] 0, ∀ u ∈ Icc (x ε) (y ε),
      |φ ε u - c * (if b_right then M.F (y ε) - M.F u else M.F u - M.F (x ε))| ≤ C * ε ^ 2) :
    Tendsto (fun ε => (∫ u in x ε..y ε, φ ε u) / ε ^ 2)
      (𝓝[>] 0) (nhds (c * L ^ 2 / (2 * M.f w))) := by
  have hfw : 0 < M.f w := M.hf_pos w (Ioo_subset_Icc_self hw)
  obtain ⟨fmin, hfmin, hflo⟩ := M.exists_f_min
  obtain ⟨_, _, hfhi⟩ := M.exists_f_max
  rw [Metric.tendsto_nhds]; intro η hη
  let L_sq : ℝ := L ^ 2
  have hLsq_pos : 0 < L_sq := sq_pos_of_pos hL
  let η_f := min (M.f w / 2) (η * M.f w ^ 2 / (8 * c * (L_sq + 1)))
  have hηf : 0 < η_f := lt_min (by positivity) (by positivity)
  have hf_lo_pos : 0 < M.f w - η_f := by linarith [min_le_left (M.f w / 2) (η * M.f w ^ 2 / (8 * c * (L_sq + 1)))]
  obtain ⟨δf, hδf, hfc⟩ := Metric.continuousWithinAt_iff.mp (M.hf_cont w (Ioo_subset_Icc_self hw)) η_f hηf
  have hFsq_near : ∀ᶠ ε in 𝓝[>] 0,
      dist (((M.F (y ε) - M.F (x ε)) / ε) ^ 2) L_sq < min 1 (η * M.f w / (4 * c)) :=
    Metric.tendsto_nhds.mp (hF_lim.pow 2) (min 1 (η * M.f w / (4 * c)))
      (lt_min zero_lt_one (by positivity))
  have hF_up : ∀ᶠ ε in 𝓝[>] 0, (M.F (y ε) - M.F (x ε)) / ε < L + 1 :=
    hF_lim.eventually (Iio_mem_nhds (by linarith))
  have hx_near : ∀ᶠ ε in 𝓝[>] 0, dist (x ε) w < δf := Metric.tendsto_nhds.mp hx_lim δf hδf
  have hy_near : ∀ᶠ ε in 𝓝[>] 0, dist (y ε) w < δf := Metric.tendsto_nhds.mp hy_lim δf hδf
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos hη hfmin) (by positivity : 0 < 8 * (C + 1) * (L + 1))),
    hdom, happrox, hFsq_near, hF_up, hx_near, hy_near] with ε hε hd hap hFsq hFup hxd hyd
  rcases hd with ⟨hxa, hxy, hy1, hφc⟩
  set ΔF := M.F (y ε) - M.F (x ε)
  let lin : ℝ → ℝ := fun u => if b_right then M.F (y ε) - M.F u else M.F u - M.F (x ε)
  have hfn : ∀ u ∈ Icc (x ε) (y ε), M.f w - η_f ≤ M.f u ∧ M.f u ≤ M.f w + η_f := fun u hu => by
    have hd : dist u w < δf := by
      rw [Real.dist_eq] at hxd hyd ⊢; rw [abs_lt] at hxd hyd ⊢
      constructor <;> linarith [hu.1, hu.2]
    have h := hfc ⟨le_trans hxa hu.1, le_trans hu.2 hy1⟩ hd
    rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
  obtain ⟨hlin_c, hI_lin_b⟩ := quad_F_lin_bounds M b_right hxa hxy hy1 hηf hf_lo_pos hfn
  have hI_err : |(∫ u in x ε..y ε, φ ε u) - c * ∫ u in x ε..y ε, lin u| ≤ C * ε ^ 2 * (y ε - x ε) := by
    have hsub_eq : (∫ u in x ε..y ε, φ ε u) - c * ∫ u in x ε..y ε, lin u =
        ∫ u in x ε..y ε, (φ ε u - c * lin u) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        (hφc.mono (by rw [uIcc_of_le hxy])).intervalIntegrable ((hlin_c.mono (by rw [uIcc_of_le hxy])).intervalIntegrable.const_mul c)]
    rw [hsub_eq]
    calc _ ≤ ∫ u in x ε..y ε, |φ ε u - c * lin u| := intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ _ in x ε..y ε, C * ε ^ 2 ∂volume :=
          intervalIntegral.integral_mono_on hxy
            (((hφc.sub (continuousOn_const.mul hlin_c)).abs).mono (by rw [uIcc_of_le hxy])).intervalIntegrable
            intervalIntegrable_const hap
      _ = C * ε ^ 2 * (y ε - x ε) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hlip := (M.F_lipschitz_bounds ⟨hxa, le_trans hxy hy1⟩ ⟨le_trans hxa hxy, hy1⟩ hxy hflo hfhi).1
  have hyx_le : y ε - x ε ≤ (L + 1) * ε / fmin := by
    have hΔ : ΔF < (L + 1) * ε := (div_lt_iff₀ hε.1).mp hFup
    rw [le_div_iff₀ hfmin]; linarith
  have hE1 : |(∫ u in x ε..y ε, φ ε u) / ε ^ 2 - c * (∫ u in x ε..y ε, lin u) / ε ^ 2| < η / 4 := by
    rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hε.1)]
    have h1 : C * ε ^ 2 * (y ε - x ε) / ε ^ 2 = C * (y ε - x ε) := by
      rw [mul_assoc, mul_comm (ε ^ 2), ← mul_assoc, mul_div_cancel_right₀ _ (sq_pos_of_pos hε.1).ne']
    have h2 : C * (y ε - x ε) ≤ (C + 1) * ((L + 1) * ε / fmin) := by
      have hpos : 0 ≤ (L + 1) * ε / fmin := by have := hε.1; positivity
      have hsub : (C + 1) * ((L + 1) * ε / fmin) - C * ((L + 1) * ε / fmin) = (L + 1) * ε / fmin := by ring
      exact le_trans (mul_le_mul_of_nonneg_left hyx_le hC) (by linarith only [hpos, hsub])
    have h3 : (C + 1) * ((L + 1) * ε / fmin) < η / 4 := by
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C + 1) * (L + 1))).mp hε.2
      rw [mul_div_assoc', div_lt_iff₀ hfmin]
      have hcomm : (C + 1) * ((L + 1) * ε) * 8 = ε * (8 * (C + 1) * (L + 1)) := by ring
      have hpos : 0 < η * fmin := mul_pos hη hfmin
      linarith only [hlt, hcomm, hpos]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hI_err (sq_nonneg ε)) (by rw [h1]; exact lt_of_le_of_lt h2 h3)
  have hFsq_abs : |(ΔF / ε) ^ 2 - L_sq| < min 1 (η * M.f w / (4 * c)) := by rwa [Real.dist_eq] at hFsq
  have hE2 : |c * (ΔF ^ 2 / (2 * M.f w)) / ε ^ 2 - c * L_sq / (2 * M.f w)| < η / 4 := by
    have heq : c * (ΔF ^ 2 / (2 * M.f w)) / ε ^ 2 - c * L_sq / (2 * M.f w) =
        (c / (2 * M.f w)) * ((ΔF / ε) ^ 2 - L_sq) := by
      rw [div_pow]; field_simp [hfw.ne', hε.1.ne']
    rw [heq, abs_mul, abs_of_pos (by positivity : 0 < c / (2 * M.f w))]
    have hlt : |(ΔF / ε) ^ 2 - L_sq| < η * M.f w / (4 * c) := lt_of_lt_of_le hFsq_abs (min_le_right _ _)
    have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < c / (2 * M.f w))
    have hsimp : (c / (2 * M.f w)) * (η * M.f w / (4 * c)) = η / 8 := by field_simp [hc.ne', hfw.ne']; ring
    linarith only [hmul, hsimp, hη]
  have hE3 : c * ((ΔF ^ 2 / 2) / (M.f w - η_f) - (ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 ≤ η / 2 := by
    have hΔ2 : (ΔF / ε) ^ 2 ≤ L_sq + 1 := by
      have h1 : |(ΔF / ε) ^ 2 - L_sq| < 1 := lt_of_lt_of_le hFsq_abs (min_le_left _ _)
      linarith only [(abs_lt.mp h1).2]
    have hdiff_eq : 1 / (M.f w - η_f) - 1 / (M.f w + η_f) = 2 * η_f / ((M.f w - η_f) * (M.f w + η_f)) := by
      field_simp [hf_lo_pos.ne', (by positivity : M.f w + η_f ≠ 0)]; ring
    have hden_ge : M.f w ^ 2 / 2 ≤ (M.f w - η_f) * (M.f w + η_f) := by
      have hle : η_f ≤ M.f w / 2 := min_le_left _ _; nlinarith only [hfw, hηf, hle]
    have hηf_le : η_f * (8 * c * (L_sq + 1)) ≤ η * M.f w ^ 2 :=
      (le_div_iff₀ (by positivity : 0 < 8 * c * (L_sq + 1))).mp (min_le_right _ _)
    have hfrac : 2 * η_f / ((M.f w - η_f) * (M.f w + η_f)) ≤ η / (2 * c * (L_sq + 1)) := by
      rw [div_le_div_iff₀ (mul_pos hf_lo_pos (by positivity)) (by positivity)]
      nlinarith only [hden_ge, hηf_le, hc, hη, hLsq_pos]
    have hrew : c * ((ΔF ^ 2 / 2) / (M.f w - η_f) - (ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 =
        (c / 2) * (ΔF / ε) ^ 2 * (1 / (M.f w - η_f) - 1 / (M.f w + η_f)) := by
      rw [div_pow]; field_simp [hε.1.ne', hf_lo_pos.ne', (by positivity : M.f w + η_f ≠ 0)]
    rw [hrew, hdiff_eq]
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hΔ2 (by positivity : 0 ≤ c / 2)) hfrac (by positivity) (by positivity)
    have hsimp : (c / 2) * (L_sq + 1) * (η / (2 * c * (L_sq + 1))) = η / 4 := by
      field_simp [hc.ne', (by positivity : L_sq + 1 ≠ 0)]; ring
    linarith only [hmul, hsimp, hη]
  have hmid_in : (ΔF ^ 2 / 2) / (M.f w + η_f) ≤ ΔF ^ 2 / (2 * M.f w) ∧
      ΔF ^ 2 / (2 * M.f w) ≤ (ΔF ^ 2 / 2) / (M.f w - η_f) := by
    constructor
    · rw [div_div]; exact div_le_div_of_nonneg_left (sq_nonneg ΔF) (by positivity) (by linarith)
    · rw [div_div]; exact div_le_div_of_nonneg_left (sq_nonneg ΔF) (by linarith) (by linarith)
  have hlin_diff : |c * (∫ u in x ε..y ε, lin u) / ε ^ 2 - c * (ΔF ^ 2 / (2 * M.f w)) / ε ^ 2| ≤ η / 2 := by
    rw [abs_le]
    have h1 : c * ((ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 ≤ c * (∫ u in x ε..y ε, lin u) / ε ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI_lin_b.1 hc.le) (sq_nonneg ε)
    have h2 : c * (∫ u in x ε..y ε, lin u) / ε ^ 2 ≤ c * ((ΔF ^ 2 / 2) / (M.f w - η_f)) / ε ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hI_lin_b.2 hc.le) (sq_nonneg ε)
    have h3 : c * ((ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 ≤ c * (ΔF ^ 2 / (2 * M.f w)) / ε ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_in.1 hc.le) (sq_nonneg ε)
    have h4 : c * (ΔF ^ 2 / (2 * M.f w)) / ε ^ 2 ≤ c * ((ΔF ^ 2 / 2) / (M.f w - η_f)) / ε ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmid_in.2 hc.le) (sq_nonneg ε)
    have hsub : c * ((ΔF ^ 2 / 2) / (M.f w - η_f)) / ε ^ 2 - c * ((ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 ≤ η / 2 := by
      linarith only [hE3, show c * ((ΔF ^ 2 / 2) / (M.f w - η_f)) / ε ^ 2 - c * ((ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 =
        c * ((ΔF ^ 2 / 2) / (M.f w - η_f) - (ΔF ^ 2 / 2) / (M.f w + η_f)) / ε ^ 2 by ring]
    constructor <;> linarith only [h1, h2, h3, h4, hsub]
  rw [Real.dist_eq]
  have htri1 := abs_sub_le ((∫ u in x ε..y ε, φ ε u) / ε ^ 2)
    (c * (∫ u in x ε..y ε, lin u) / ε ^ 2) (c * L_sq / (2 * M.f w))
  have htri2 := abs_sub_le (c * (∫ u in x ε..y ε, lin u) / ε ^ 2)
    (c * (ΔF ^ 2 / (2 * M.f w)) / ε ^ 2) (c * L_sq / (2 * M.f w))
  linarith only [htri1, htri2, hE1, hlin_diff, hE2]

/-- Reusable quadratic limit for `dF`-integrals (`* M.f v`) of linearized CDF gaps. -/
private lemma quad_F_df_tendsto (M : Market) {c L C : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hC : 0 ≤ C) (b_right : Bool)
    {x y : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hF_lim : Tendsto (fun ε => (M.F (y ε) - M.F (x ε)) / ε) (𝓝[>] 0) (nhds L))
    (hdom : ∀ᶠ ε in 𝓝[>] 0, M.a ≤ x ε ∧ x ε ≤ y ε ∧ y ε ≤ 1 ∧ ContinuousOn (ψ ε) (Icc (x ε) (y ε)))
    (happrox : ∀ᶠ ε in 𝓝[>] 0, ∀ v ∈ Icc (x ε) (y ε),
      |ψ ε v - c * (if b_right then M.F (y ε) - M.F v else M.F v - M.F (x ε))| ≤ C * ε ^ 2) :
    Tendsto (fun ε => (∫ v in x ε..y ε, ψ ε v * M.f v) / ε ^ 2)
      (𝓝[>] 0) (nhds (c * L ^ 2 / 2)) := by
  rw [Metric.tendsto_nhds]; intro η hη
  have hFsq_near : ∀ᶠ ε in 𝓝[>] 0, dist (((M.F (y ε) - M.F (x ε)) / ε) ^ 2) (L ^ 2) < η / (2 * c) :=
    Metric.tendsto_nhds.mp (hF_lim.pow 2) (η / (2 * c)) (by positivity)
  have hF_up : ∀ᶠ ε in 𝓝[>] 0, (M.F (y ε) - M.F (x ε)) / ε < L + 1 :=
    hF_lim.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη (by positivity : 0 < 4 * (C + 1) * (L + 1))),
    hdom, happrox, hFsq_near, hF_up] with ε hε hd hap hFsq hFup
  rcases hd with ⟨hxa, hxy, hy1, hψc⟩
  set ΔF := M.F (y ε) - M.F (x ε)
  let lin : ℝ → ℝ := fun v => if b_right then M.F (y ε) - M.F v else M.F v - M.F (x ε)
  have hFc_xy : ContinuousOn M.F (Icc (x ε) (y ε)) := M.F_continuousOn.mono (Icc_subset_Icc hxa hy1)
  have hfc_xy : ContinuousOn M.f (Icc (x ε) (y ε)) := M.hf_cont.mono (Icc_subset_Icc hxa hy1)
  have hlin_c : ContinuousOn lin (Icc (x ε) (y ε)) := by
    dsimp [lin]; cases b_right
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hFc_xy.sub continuousOn_const
    · simp only [↓reduceIte]; exact continuousOn_const.sub hFc_xy
  have hI_ref : ∫ v in x ε..y ε, c * lin v * M.f v = c * ΔF ^ 2 / 2 := by
    have hmul : ∫ v in x ε..y ε, c * lin v * M.f v = c * ∫ v in x ε..y ε, lin v * M.f v := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext v; ring
    rw [hmul]
    cases b_right
    · have h := integral_F_sub_mul_f M (M.F (x ε)) hxa hxy hy1
      have h1 : ∫ v in x ε..y ε, lin v * M.f v = ΔF ^ 2 / 2 := by simpa [lin, ΔF] using h
      rw [h1]; ring
    · have h := integral_F_sub_mul_f M (M.F (y ε)) hxa hxy hy1
      have hneg : ∫ v in x ε..y ε, lin v * M.f v = -(∫ v in x ε..y ε, (M.F v - M.F (y ε)) * M.f v) := by
        rw [← intervalIntegral.integral_neg]; congr 1; ext v; simp only [lin, ↓reduceIte]; ring
      rw [hneg, h]; dsimp [ΔF]; ring
  have hI_err : |(∫ v in x ε..y ε, ψ ε v * M.f v) - c * ΔF ^ 2 / 2| ≤ C * ε ^ 2 * ΔF := by
    have hsub_eq : (∫ v in x ε..y ε, ψ ε v * M.f v) - c * ΔF ^ 2 / 2 =
        ∫ v in x ε..y ε, (ψ ε v * M.f v - c * lin v * M.f v) := by
      rw [← hI_ref]
      exact (intervalIntegral.integral_sub
        ((hψc.mul hfc_xy).mono (by rw [uIcc_of_le hxy])).intervalIntegrable
        (((continuousOn_const.mul hlin_c).mul hfc_xy).mono (by rw [uIcc_of_le hxy])).intervalIntegrable).symm
    rw [hsub_eq]
    have hpt : ∀ v ∈ Icc (x ε) (y ε), |ψ ε v * M.f v - c * lin v * M.f v| ≤ (C * ε ^ 2) * M.f v := fun v hv => by
      have hfpos := (M.hf_pos v ⟨le_trans hxa hv.1, le_trans hv.2 hy1⟩).le
      rw [← sub_mul, abs_mul, abs_of_nonneg hfpos]
      exact mul_le_mul_of_nonneg_right (hap v hv) hfpos
    calc _ ≤ ∫ v in x ε..y ε, |ψ ε v * M.f v - c * lin v * M.f v| :=
          intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ v in x ε..y ε, (C * ε ^ 2) * M.f v :=
          intervalIntegral.integral_mono_on hxy
            ((((hψc.mul hfc_xy).sub ((continuousOn_const.mul hlin_c).mul hfc_xy)).abs).mono (by rw [uIcc_of_le hxy])).intervalIntegrable
            ((hfc_xy.mono (by rw [uIcc_of_le hxy])).intervalIntegrable.const_mul _) hpt
      _ = C * ε ^ 2 * ΔF := by
          rw [intervalIntegral.integral_const_mul, ← M.F_sub_eq_integral hxa hxy hy1]
  have hE1 : |(∫ v in x ε..y ε, ψ ε v * M.f v) / ε ^ 2 - (c * ΔF ^ 2 / 2) / ε ^ 2| < η / 2 := by
    rw [← sub_div, abs_div, abs_of_pos (sq_pos_of_pos hε.1)]
    have h1 : C * ε ^ 2 * ΔF / ε ^ 2 = C * ΔF := by field_simp [hε.1.ne']
    have hΔ : ΔF < (L + 1) * ε := (div_lt_iff₀ hε.1).mp hFup
    have hΔnn : 0 ≤ ΔF := sub_nonneg.mpr (M.F_strictMonoOn.monotoneOn ⟨hxa, le_trans hxy hy1⟩ ⟨le_trans hxa hxy, hy1⟩ hxy)
    have h2 : C * ΔF ≤ (C + 1) * ((L + 1) * ε) := by nlinarith [hC, hL, hε.1, hΔ, hΔnn]
    have h3 : (C + 1) * ((L + 1) * ε) < η / 2 := by
      have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C + 1) * (L + 1))).mp hε.2
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hI_err (sq_nonneg ε)) (by rw [h1]; linarith)
  have hE2 : |(c * ΔF ^ 2 / 2) / ε ^ 2 - c * L ^ 2 / 2| < η / 2 := by
    have heq : (c * ΔF ^ 2 / 2) / ε ^ 2 - c * L ^ 2 / 2 = (c / 2) * ((ΔF / ε) ^ 2 - L ^ 2) := by
      field_simp [hε.1.ne']
    rw [heq, abs_mul, abs_of_pos (half_pos hc)]
    have hlt : |(ΔF / ε) ^ 2 - L ^ 2| < η / (2 * c) := by rwa [Real.dist_eq] at hFsq
    calc _ < (c / 2) * (η / (2 * c)) := mul_lt_mul_of_pos_left hlt (half_pos hc)
      _ = η / 4 := by field_simp [hc.ne']; ring
      _ < η / 2 := by linarith
  rw [Real.dist_eq]
  linarith [abs_sub_le ((∫ v in x ε..y ε, ψ ε v * M.f v) / ε ^ 2) ((c * ΔF ^ 2 / 2) / ε ^ 2) (c * L ^ 2 / 2), hE1, hE2]

private lemma slackDev_coord_limits (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    Tendsto (fun ε => slackDelta M ρ₁ ρ₂ ε / ε) (𝓝[>] 0) (nhds 1) ∧
    Tendsto (slackAlpha M ρ₁ ρ₂) (𝓝[>] 0) (nhds w) ∧
    Tendsto (slackV2 M ρ₁ ρ₂) (𝓝[>] 0) (nhds w) ∧
    Tendsto (slackVa M ρ₁ ρ₂) (𝓝[>] 0) (nhds w) := by
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  obtain ⟨Cδ, hCδ, hδs⟩ := slackDelta_spec M hρ1_0 hρ12 hρ2_a
  obtain ⟨fmin, hfmin, hflo⟩ := M.exists_f_min
  obtain ⟨_, _, hfhi⟩ := M.exists_f_max
  set w := slackW M ρ₁ ρ₂
  have hδ_div : Tendsto (fun ε => slackDelta M ρ₁ ρ₂ ε / ε) (𝓝[>] 0) (nhds 1) := by
    rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [Ioo_mem_nhdsGT (lt_min hεmax (div_pos hη (by linarith : 0 < Cδ + 1)))] with ε hε
    have hε' : ε ∈ Ioo 0 (slackEpsMax M ρ₁ ρ₂) := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
    have hq := (hδs ε hε').2.2
    rw [Real.dist_eq, show slackDelta M ρ₁ ρ₂ ε / ε - 1 = (slackDelta M ρ₁ ρ₂ ε - ε) / ε by field_simp [hε.1.ne'],
      abs_div, abs_of_pos hε.1, div_lt_iff₀ hε.1]
    have hlt : ε * (Cδ + 1) < η := (lt_div_iff₀ (by linarith)).mp (lt_of_lt_of_le hε.2 (min_le_right _ _))
    nlinarith [hq, hε.1]
  have hinv_near : ∀ (z : ℝ → ℝ),
      (∀ᶠ ε in 𝓝[>] 0, z ε ∈ Icc M.a 1 ∧ |M.F (z ε) - M.F w| ≤ 2 * ε) →
      Tendsto z (𝓝[>] 0) (nhds w) := by
    intro z hz
    rw [Metric.tendsto_nhds]; intro η hη
    filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos hfmin hη) (by norm_num : (0 : ℝ) < 2)), hz] with ε hε hzε
    rw [Real.dist_eq]
    have hlip : fmin * |z ε - w| ≤ |M.F (z ε) - M.F w| := by
      rcases le_total (z ε) w with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr (M.F_strictMonoOn.monotoneOn hzε.1 (Ioo_subset_Icc_self hws.1) hle))]
        linarith [(M.F_lipschitz_bounds hzε.1 (Ioo_subset_Icc_self hws.1) hle hflo hfhi).1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (sub_nonneg.mpr (M.F_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hws.1) hzε.1 hle))]
        exact (M.F_lipschitz_bounds (Ioo_subset_Icc_self hws.1) hzε.1 hle hflo hfhi).1
    have h2 : 2 * ε < fmin * η := by linarith [hε.2]
    nlinarith [hlip, hzε.2, hfmin]
  refine ⟨hδ_div, hinv_near _ ?_, hinv_near _ ?_, hinv_near _ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
    have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
    have hδb := (hδs ε hε).1
    refine ⟨⟨hc.2.2.1.le, by linarith [hc.2.2.2.1, hws.1.2]⟩, ?_⟩
    rw [hc.2.2.2.2.2.2.2.2.2.2.1, sub_sub_cancel_left, abs_neg, abs_of_pos hδb.1]; exact hδb.2.le
  · filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
    have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
    refine ⟨⟨by linarith [hws.1.1, hc.2.2.2.2.1], by linarith [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]⟩, ?_⟩
    have hFv2 : M.F (slackV2 M ρ₁ ρ₂ ε) = M.F w + ε := hc.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hFv2, add_sub_cancel_left, abs_of_pos hε.1]; linarith [hε.1]
  · filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
    have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
    refine ⟨⟨by linarith [hws.1.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1], hc.2.2.2.2.2.2.2.1.le⟩, ?_⟩
    have hFva : M.F (slackVa M ρ₁ ρ₂ ε) = M.F w + 2 * ε := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hFva, add_sub_cancel_left, abs_of_pos (by linarith [hε.1])]

private lemma slackDev_P1_tendsto (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    Tendsto (fun ε => (∫ u in slackAlpha M ρ₁ ρ₂ ε..w,
        (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) / ε ^ 2)
      (𝓝[>] 0) (nhds (((M.n : ℝ) - 1) * A ^ (M.n - 2) / (2 * M.f w))) := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  obtain ⟨_, _, hδs⟩ := slackDelta_spec M hρ1_0 hρ12 hρ2_a
  obtain ⟨hδ_div, hα_lim, _, _⟩ := slackDev_coord_limits M hρ1_0 hρ12 hρ2_a
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set K := ((M.n : ℝ) - 1) * A ^ (M.n - 2)
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hKpos : 0 < K := mul_pos M.n_sub_one_pos_real (pow_pos hApos _)
  obtain ⟨Cp, hCp, hp_bnd⟩ := pow_first_order_bound (M.n - 1) A
  have hn1c : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega)]; simp
  have hn2c : M.n - 1 - 1 = M.n - 2 := by omega
  have h := quad_F_dv_tendsto M hws.1 hKpos zero_lt_one (by positivity : 0 ≤ 4 * Cp) true
    (x := slackAlpha M ρ₁ ρ₂) (y := fun _ => w) (φ := fun _ u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))
    hα_lim tendsto_const_nhds
    (hδ_div.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
      rw [hc.2.2.2.2.2.2.2.2.2.2.1]; ring))
    (by
      filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
      refine ⟨hc.2.2.1.le, hc.2.2.2.1.le, hws.1.2.le,
        continuousOn_const.sub ((continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hc.2.2.1.le hws.1.2.le))).pow _)⟩)
    (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hεmax (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε
      have hε' : ε ∈ Ioo 0 (slackEpsMax M ρ₁ ρ₂) := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hε4 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε'.1 hε'.2
      have hδb := (hδs ε hε').1
      have hqFw : q + M.F w = A := hb.2.2.2.2.2.2.2.2
      intro u hu
      simp only [↓reduceIte]
      have hα_1 : slackAlpha M ρ₁ ρ₂ ε ≤ 1 := by linarith [hc.2.2.2.1, hws.1.2]
      have hFu1 : M.F (slackAlpha M ρ₁ ρ₂ ε) ≤ M.F u :=
        M.F_strictMonoOn.monotoneOn ⟨hc.2.2.1.le, hα_1⟩ ⟨le_trans hc.2.2.1.le hu.1, le_trans hu.2 hws.1.2.le⟩ hu.1
      have hFu2 : M.F u ≤ M.F w :=
        M.F_strictMonoOn.monotoneOn ⟨le_trans hc.2.2.1.le hu.1, le_trans hu.2 hws.1.2.le⟩ (Ioo_subset_Icc_self hws.1) hu.2
      have hdnn : 0 ≤ M.F w - M.F u := sub_nonneg.mpr hFu2
      have hdle : M.F w - M.F u ≤ 2 * ε := by linarith [hc.2.2.2.2.2.2.2.2.2.2.1, hFu1, hδb.2]
      have hp := hp_bnd (-(M.F w - M.F u)) (by rw [abs_neg, abs_of_nonneg hdnn]; linarith [hdle, hε4])
      rw [hn1c, hn2c, show A + -(M.F w - M.F u) = q + M.F u by linarith [hqFw]] at hp
      have heq : (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) - K * (M.F w - M.F u) =
          -((q + M.F u) ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * -(M.F w - M.F u)) := by
        dsimp [K]; ring
      rw [heq, abs_neg]
      have hsq : (-(M.F w - M.F u)) ^ 2 ≤ 4 * ε ^ 2 := by nlinarith only [hdnn, hdle]
      exact le_trans hp (by linarith only [mul_le_mul_of_nonneg_left hsq hCp]))
  simpa [one_pow, mul_one] using h

private lemma slackDev_P2_tendsto (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    Tendsto (fun ε => (∫ v in slackAlpha M ρ₁ ρ₂ ε..w,
        (v * (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) +
          ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) * M.f v) / ε ^ 2)
      (𝓝[>] 0) (nhds (w * (((M.n : ℝ) - 1) * A ^ (M.n - 2)) / 2)) := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  obtain ⟨_, _, hδs⟩ := slackDelta_spec M hρ1_0 hρ12 hρ2_a
  obtain ⟨hδ_div, _, _, _⟩ := slackDev_coord_limits M hρ1_0 hρ12 hρ2_a
  obtain ⟨fmin, hfmin, hflo⟩ := M.exists_f_min
  obtain ⟨_, _, hfhi⟩ := M.exists_f_max
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set K := ((M.n : ℝ) - 1) * A ^ (M.n - 2)
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hwpos : 0 < w := lt_of_le_of_lt M.ha0 hws.1.1
  have hKpos : 0 < K := mul_pos M.n_sub_one_pos_real (pow_pos hApos _)
  obtain ⟨Cp, hCp, hp_bnd⟩ := pow_first_order_bound (M.n - 1) A
  have hn1c : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega)]; simp
  have hn2c : M.n - 1 - 1 = M.n - 2 := by omega
  have hqFw : q + M.F w = A := hb.2.2.2.2.2.2.2.2
  let C₂ : ℝ := 8 * K / fmin + 8 * Cp
  have h := quad_F_df_tendsto M (mul_pos hwpos hKpos) zero_lt_one (by positivity : 0 ≤ C₂) true
    (x := slackAlpha M ρ₁ ρ₂) (y := fun _ => w)
    (ψ := fun _ v => v * (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) +
      ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)))
    (hδ_div.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
      rw [hc.2.2.2.2.2.2.2.2.2.2.1]; ring))
    (by
      filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
      set α := slackAlpha M ρ₁ ρ₂ ε
      have hqFc : ContinuousOn (fun u => (q + M.F u) ^ (M.n - 1)) (Icc α w) :=
        (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hc.2.2.1.le hws.1.2.le))).pow _
      have hdiffc : ContinuousOn (fun u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) (Icc α w) :=
        continuousOn_const.sub hqFc
      have hprim := continuousOn_primitive_Icc hc.2.2.2.1.le hdiffc
      have htail : ContinuousOn (fun v => ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) (Icc α w) :=
        ((continuousOn_const (c := ∫ u in α..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)))).sub hprim).congr (fun v hv => by
          have hi1 : IntervalIntegrable (fun u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) volume α v :=
            (hdiffc.mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc le_rfl hv.2)).intervalIntegrable
          have hi2 : IntervalIntegrable (fun u => A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) volume v w :=
            (hdiffc.mono (by rw [uIcc_of_le hv.2]; exact Icc_subset_Icc hv.1 le_rfl)).intervalIntegrable
          simp only [Pi.sub_apply]
          linarith only [intervalIntegral.integral_add_adjacent_intervals hi1 hi2])
      exact ⟨hc.2.2.1.le, hc.2.2.2.1.le, hws.1.2.le, (continuousOn_id.mul hdiffc).add htail⟩)
    (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hεmax (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε
      have hε' : ε ∈ Ioo 0 (slackEpsMax M ρ₁ ρ₂) := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hε4 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε'.1 hε'.2
      have hδb := (hδs ε hε').1
      set α := slackAlpha M ρ₁ ρ₂ ε
      have hα_1 : α ≤ 1 := by linarith [hc.2.2.2.1, hws.1.2]
      have hlip := (M.F_lipschitz_bounds ⟨hc.2.2.1.le, hα_1⟩ (Ioo_subset_Icc_self hws.1) hc.2.2.2.1.le hflo hfhi).1
      rw [hc.2.2.2.2.2.2.2.2.2.2.1] at hlip
      have hwα_le : w - α ≤ 2 * ε / fmin := by rw [le_div_iff₀ hfmin]; linarith [hδb.2]
      have hwa1 : w - α ≤ 1 := by linarith [M.ha0, hc.2.2.1, hws.1.2]
      have hFc_αw : ContinuousOn M.F (Icc α w) := M.F_continuousOn.mono (Icc_subset_Icc hc.2.2.1.le hws.1.2.le)
      intro v hv
      simp only [↓reduceIte]
      have hv_mem : v ∈ Icc M.a 1 := ⟨le_trans hc.2.2.1.le hv.1, le_trans hv.2 hws.1.2.le⟩
      have hFu1 : M.F α ≤ M.F v := M.F_strictMonoOn.monotoneOn ⟨hc.2.2.1.le, hα_1⟩ hv_mem hv.1
      have hFu2 : M.F v ≤ M.F w := M.F_strictMonoOn.monotoneOn hv_mem (Ioo_subset_Icc_self hws.1) hv.2
      have hdnn : 0 ≤ M.F w - M.F v := sub_nonneg.mpr hFu2
      have hdle : M.F w - M.F v ≤ 2 * ε := by linarith [hc.2.2.2.2.2.2.2.2.2.2.1, hFu1, hδb.2]
      have hΔ_err : |(A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) - K * (M.F w - M.F v)| ≤ 4 * Cp * ε ^ 2 := by
        have hp := hp_bnd (-(M.F w - M.F v)) (by rw [abs_neg, abs_of_nonneg hdnn]; linarith [hdle, hε4])
        rw [hn1c, hn2c, show A + -(M.F w - M.F v) = q + M.F v by linarith [hqFw]] at hp
        have heq : (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) - K * (M.F w - M.F v) =
            -((q + M.F v) ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * -(M.F w - M.F v)) := by dsimp [K]; ring
        rw [heq, abs_neg]
        have hsq : (-(M.F w - M.F v)) ^ 2 ≤ 4 * ε ^ 2 := by nlinarith only [hdnn, hdle]
        exact le_trans hp (by linarith only [mul_le_mul_of_nonneg_left hsq hCp])
      have htail_nn : 0 ≤ ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) :=
        intervalIntegral.integral_nonneg hv.2 (fun u hu => by
          have hum : u ∈ Icc M.a 1 := ⟨le_trans hv_mem.1 hu.1, le_trans hu.2 hws.1.2.le⟩
          have hFuw : M.F u ≤ M.F w := M.F_strictMonoOn.monotoneOn hum (Ioo_subset_Icc_self hws.1) hu.2
          have hnn : 0 ≤ q + M.F u := by linarith [(M.F_mem_Icc hum).1, hb.2.2.1]
          linarith [pow_le_pow_left₀ hnn (by linarith [hFuw, hqFw] : q + M.F u ≤ A) (M.n - 1)])
      have htail_le : ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) ≤ (2 * K * ε + 4 * Cp * ε ^ 2) * (w - α) := by
        have h1_nn : 0 ≤ 2 * K * ε + 4 * Cp * ε ^ 2 := by have := hε.1; positivity
        calc _ ≤ ∫ _ in v..w, (2 * K * ε + 4 * Cp * ε ^ 2) ∂volume := by
              apply intervalIntegral.integral_mono_on hv.2
                ((continuousOn_const.sub ((continuousOn_const.add hFc_αw).pow _)).mono (by rw [uIcc_of_le hv.2]; exact Icc_subset_Icc hv.1 le_rfl)).intervalIntegrable
                intervalIntegrable_const
              intro u hu
              have hum : u ∈ Icc M.a 1 := ⟨le_trans hv_mem.1 hu.1, le_trans hu.2 hws.1.2.le⟩
              have hFu1' : M.F α ≤ M.F u := M.F_strictMonoOn.monotoneOn ⟨hc.2.2.1.le, hα_1⟩ hum (le_trans hv.1 hu.1)
              have hFu2' : M.F u ≤ M.F w := M.F_strictMonoOn.monotoneOn hum (Ioo_subset_Icc_self hws.1) hu.2
              have hdnn' : 0 ≤ M.F w - M.F u := sub_nonneg.mpr hFu2'
              have hdle' : M.F w - M.F u ≤ 2 * ε := by linarith [hc.2.2.2.2.2.2.2.2.2.2.1, hFu1', hδb.2]
              have hpu := hp_bnd (-(M.F w - M.F u)) (by rw [abs_neg, abs_of_nonneg hdnn']; linarith [hdle', hε4])
              rw [hn1c, hn2c, show A + -(M.F w - M.F u) = q + M.F u by linarith [hqFw]] at hpu
              have hlo := (abs_le.mp hpu).1
              have hKbd : K * (M.F w - M.F u) ≤ 2 * K * ε := by nlinarith only [hKpos, hdle']
              have hCbd : Cp * (-(M.F w - M.F u)) ^ 2 ≤ 4 * Cp * ε ^ 2 := by
                have hsq : (-(M.F w - M.F u)) ^ 2 ≤ 4 * ε ^ 2 := by nlinarith only [hdnn', hdle']
                linarith only [mul_le_mul_of_nonneg_left hsq hCp]
              have hneg_k : ((M.n : ℝ) - 1) * A ^ (M.n - 2) * -(M.F w - M.F u) = -(K * (M.F w - M.F u)) := by dsimp [K]; ring
              simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply]
              have hq_def : slackQw M ρ₁ ρ₂ = q := rfl
              rw [hq_def]
              linarith only [hlo, hKbd, hCbd, hneg_k]
          _ = (2 * K * ε + 4 * Cp * ε ^ 2) * (w - v) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ (2 * K * ε + 4 * Cp * ε ^ 2) * (w - α) := mul_le_mul_of_nonneg_left (by linarith [hv.1]) h1_nn
      have hsplit : (v * (A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) +
          ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))) - w * K * (M.F w - M.F v) =
          v * ((A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) - K * (M.F w - M.F v)) -
          (w - v) * K * (M.F w - M.F v) +
          ∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)) := by ring
      rw [hsplit]
      have h1 : |v * ((A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) - K * (M.F w - M.F v))| ≤ 4 * Cp * ε ^ 2 := by
        rw [abs_mul, abs_of_nonneg (le_trans M.ha0 hv_mem.1)]
        calc v * _ ≤ 1 * (4 * Cp * ε ^ 2) := mul_le_mul hv_mem.2 hΔ_err (abs_nonneg _) zero_le_one
          _ = 4 * Cp * ε ^ 2 := one_mul _
      have h2 : |(w - v) * K * (M.F w - M.F v)| ≤ (4 * K / fmin) * ε ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv.2) hKpos.le) hdnn)]
        have hmul1 : (w - v) * K ≤ (2 * ε / fmin) * K := mul_le_mul_of_nonneg_right (by linarith [hv.1, hwα_le]) hKpos.le
        have hmul2 : (w - v) * K * (M.F w - M.F v) ≤ (2 * ε / fmin) * K * (2 * ε) :=
          mul_le_mul hmul1 hdle hdnn (by have := hε.1; positivity)
        linarith only [hmul2, show (2 * ε / fmin) * K * (2 * ε) = (4 * K / fmin) * ε ^ 2 by ring]
      have h3 : |∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1))| ≤ (4 * K / fmin + 4 * Cp) * ε ^ 2 := by
        rw [abs_of_nonneg htail_nn]
        have h4a : 2 * K * ε * (w - α) ≤ (4 * K / fmin) * ε ^ 2 := by
          have hm1 := mul_le_mul_of_nonneg_left hwα_le (by have := hε.1; positivity : 0 ≤ 2 * K * ε)
          linarith only [hm1, show 2 * K * ε * (2 * ε / fmin) = (4 * K / fmin) * ε ^ 2 by ring]
        have h4b : 4 * Cp * ε ^ 2 * (w - α) ≤ 4 * Cp * ε ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hwa1 (by positivity : 0 ≤ 4 * Cp * ε ^ 2)
        linarith only [htail_le, h4a, h4b, show (2 * K * ε + 4 * Cp * ε ^ 2) * (w - α) = 2 * K * ε * (w - α) + 4 * Cp * ε ^ 2 * (w - α) by ring]
      have ht1 := abs_add_le
        (v * ((A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) - K * (M.F w - M.F v)) - (w - v) * K * (M.F w - M.F v))
        (∫ u in v..w, (A ^ (M.n - 1) - (q + M.F u) ^ (M.n - 1)))
      have ht2 := abs_sub
        (v * ((A ^ (M.n - 1) - (q + M.F v) ^ (M.n - 1)) - K * (M.F w - M.F v)))
        ((w - v) * K * (M.F w - M.F v))
      dsimp [C₂]; linarith only [ht1, ht2, h1, h2, h3,
        show (8 * K / fmin + 8 * Cp) * ε ^ 2 = 4 * Cp * ε ^ 2 + (4 * K / fmin) * ε ^ 2 + (4 * K / fmin + 4 * Cp) * ε ^ 2 by ring])
  simpa [one_pow, mul_one] using h

private lemma slackDev_P3_tendsto (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    Tendsto (fun ε => (∫ v in w..slackVa M ρ₁ ρ₂ ε,
        (v * (br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) -
          ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) * M.f v) / ε ^ 2)
      (𝓝[>] 0) (nhds (w * (((M.n : ℝ) - 1) * A ^ (M.n - 2)))) := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  obtain ⟨fmin, hfmin, hflo⟩ := M.exists_f_min
  obtain ⟨_, _, hfhi⟩ := M.exists_f_max
  set w := slackW M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set K := ((M.n : ℝ) - 1) * A ^ (M.n - 2)
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hwpos : 0 < w := lt_of_le_of_lt M.ha0 hws.1.1
  have hKpos : 0 < K := mul_pos M.n_sub_one_pos_real (pow_pos hApos _)
  obtain ⟨Cp, hCp, hp_bnd⟩ := pow_first_order_bound (M.n - 1) A
  have hn1c : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega)]; simp
  have hn2c : M.n - 1 - 1 = M.n - 2 := by omega
  have hA_br : A = br_Ah M w := hb.2.2.2.2.2.2.1
  let C₃ : ℝ := 4 * K / fmin + 2 * Cp
  have h := quad_F_df_tendsto M (half_pos (mul_pos hwpos hKpos)) (by norm_num : (0 : ℝ) < 2) (by positivity : 0 ≤ C₃) false
    (x := fun _ => w) (y := slackVa M ρ₁ ρ₂)
    (ψ := fun _ v => v * (br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) -
      ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)))
    ((tendsto_const_nhds (x := (2 : ℝ))).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1]; field_simp [hε.1.ne']; ring))
    (by
      filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
      have hwa : w ≤ slackVa M ρ₁ ρ₂ ε := by linarith [hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1]
      have hAc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1)) (Icc w (slackVa M ρ₁ ρ₂ ε)) := by
        unfold br_Ah; exact ((continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hws.1.1.le hc.2.2.2.2.2.2.2.1.le))).div_const 2).pow _
      have hdiffc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) (Icc w (slackVa M ρ₁ ρ₂ ε)) :=
        hAc.sub continuousOn_const
      have hprim := continuousOn_primitive_Icc hwa hdiffc
      exact ⟨hws.1.1.le, hwa, hc.2.2.2.2.2.2.2.1.le, (continuousOn_id.mul hdiffc).sub hprim⟩)
    (by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hεmax (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε
      have hε' : ε ∈ Ioo 0 (slackEpsMax M ρ₁ ρ₂) := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hε4 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε'.1 hε'.2
      set va := slackVa M ρ₁ ρ₂ ε
      have hwa : w < va := lt_trans hc.2.2.2.2.1 (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1)
      have hva_m : va ∈ Icc M.a 1 := ⟨le_trans hws.1.1.le hwa.le, hc.2.2.2.2.2.2.2.1.le⟩
      have hlip := (M.F_lipschitz_bounds (Ioo_subset_Icc_self hws.1) hva_m hwa.le hflo hfhi).1
      rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1] at hlip
      have hvaw_le : va - w ≤ 2 * ε / fmin := by rw [le_div_iff₀ hfmin]; linarith
      have hvaw1 : va - w ≤ 1 := by linarith [M.ha0, hws.1.1, hc.2.2.2.2.2.2.2.1]
      have hAc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1)) (Icc w va) := by
        unfold br_Ah; exact ((continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hws.1.1.le hva_m.2))).div_const 2).pow _
      intro v hv
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hvm : v ∈ Icc M.a 1 := ⟨le_trans hws.1.1.le hv.1, le_trans hv.2 hva_m.2⟩
      have hFv1 : M.F w ≤ M.F v := M.F_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hws.1) hvm hv.1
      have hFv2 : M.F v ≤ M.F va := M.F_strictMonoOn.monotoneOn hvm hva_m hv.2
      have hdnn : 0 ≤ (M.F v - M.F w) / 2 := by linarith
      have hdle : (M.F v - M.F w) / 2 ≤ ε := by linarith [hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hFv2]
      have hΔ_err : |(br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) - K * ((M.F v - M.F w) / 2)| ≤ Cp * ε ^ 2 := by
        have hp := hp_bnd ((M.F v - M.F w) / 2) (by rw [abs_of_nonneg hdnn]; linarith [hdle, hε4])
        rw [hn1c, hn2c, show A + (M.F v - M.F w) / 2 = br_Ah M v by rw [hA_br]; unfold br_Ah; ring] at hp
        have heq : (br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) - K * ((M.F v - M.F w) / 2) =
            br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((M.F v - M.F w) / 2) := rfl
        rw [heq]; exact le_trans hp (mul_le_mul_of_nonneg_left (by nlinarith only [hdnn, hdle]) hCp)
      have htail_nn : 0 ≤ ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) :=
        intervalIntegral.integral_nonneg hv.1 (fun u hu => by
          have hum : u ∈ Icc M.a 1 := ⟨le_trans hws.1.1.le hu.1, le_trans hu.2 hvm.2⟩
          have hFu : M.F w ≤ M.F u := M.F_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hws.1) hum hu.1
          have hge : A ≤ br_Ah M u := by rw [hA_br]; unfold br_Ah; linarith
          linarith [pow_le_pow_left₀ hApos.le hge (M.n - 1)])
      have htail_le : ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) ≤ (K * ε + Cp * ε ^ 2) * (va - w) := by
        have h1_nn : 0 ≤ K * ε + Cp * ε ^ 2 := by have := hε.1; positivity
        calc _ ≤ ∫ _ in w..v, (K * ε + Cp * ε ^ 2) ∂volume := by
              apply intervalIntegral.integral_mono_on hv.1
                ((hAc.sub continuousOn_const).mono (by rw [uIcc_of_le hv.1]; exact Icc_subset_Icc le_rfl hv.2)).intervalIntegrable
                intervalIntegrable_const
              intro u hu
              have hum : u ∈ Icc M.a 1 := ⟨le_trans hws.1.1.le hu.1, le_trans hu.2 hvm.2⟩
              have hFu1' : M.F w ≤ M.F u := M.F_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hws.1) hum hu.1
              have hFu2' : M.F u ≤ M.F va := M.F_strictMonoOn.monotoneOn hum hva_m (le_trans hu.2 hv.2)
              have hdnn' : 0 ≤ (M.F u - M.F w) / 2 := by linarith
              have hdle' : (M.F u - M.F w) / 2 ≤ ε := by linarith [hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hFu2']
              have hpu := hp_bnd ((M.F u - M.F w) / 2) (by rw [abs_of_nonneg hdnn']; linarith [hdle', hε4])
              rw [hn1c, hn2c, show A + (M.F u - M.F w) / 2 = br_Ah M u by rw [hA_br]; unfold br_Ah; ring] at hpu
              have hhi := (abs_le.mp hpu).2
              have hKbd : K * ((M.F u - M.F w) / 2) ≤ K * ε := by nlinarith only [hKpos, hdle']
              have hCbd : Cp * ((M.F u - M.F w) / 2) ^ 2 ≤ Cp * ε ^ 2 :=
                mul_le_mul_of_nonneg_left (by nlinarith only [hdnn', hdle']) hCp
              have hpos_k : ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((M.F u - M.F w) / 2) = K * ((M.F u - M.F w) / 2) := rfl
              simp only [Pi.sub_apply]
              linarith only [hhi, hKbd, hCbd, hpos_k]
          _ = (K * ε + Cp * ε ^ 2) * (v - w) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
          _ ≤ (K * ε + Cp * ε ^ 2) * (va - w) := mul_le_mul_of_nonneg_left (by linarith [hv.2]) h1_nn
      have hsplit : (v * (br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) -
          ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) - (w * K / 2) * (M.F v - M.F w) =
          v * ((br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) - K * ((M.F v - M.F w) / 2)) +
          (v - w) * K * ((M.F v - M.F w) / 2) -
          ∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) := by ring
      rw [hsplit]
      have h1 : |v * ((br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) - K * ((M.F v - M.F w) / 2))| ≤ Cp * ε ^ 2 := by
        rw [abs_mul, abs_of_nonneg (le_trans M.ha0 hvm.1)]
        calc v * _ ≤ 1 * (Cp * ε ^ 2) := mul_le_mul hvm.2 hΔ_err (abs_nonneg _) zero_le_one
          _ = Cp * ε ^ 2 := one_mul _
      have h2 : |(v - w) * K * ((M.F v - M.F w) / 2)| ≤ (2 * K / fmin) * ε ^ 2 := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hv.1) hKpos.le) hdnn)]
        have hm1 : (v - w) * K ≤ (2 * ε / fmin) * K := mul_le_mul_of_nonneg_right (by linarith [hv.2, hvaw_le]) hKpos.le
        have hm2 := mul_le_mul hm1 hdle hdnn (by have := hε.1; positivity)
        linarith only [hm2, show (2 * ε / fmin) * K * ε = (2 * K / fmin) * ε ^ 2 by ring]
      have h3 : |∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))| ≤ (2 * K / fmin + Cp) * ε ^ 2 := by
        rw [abs_of_nonneg htail_nn]
        have h4a : K * ε * (va - w) ≤ (2 * K / fmin) * ε ^ 2 := by
          have hm1 := mul_le_mul_of_nonneg_left hvaw_le (by have := hε.1; positivity : 0 ≤ K * ε)
          linarith only [hm1, show K * ε * (2 * ε / fmin) = (2 * K / fmin) * ε ^ 2 by ring]
        have h4b : Cp * ε ^ 2 * (va - w) ≤ Cp * ε ^ 2 := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hvaw1 (by positivity : 0 ≤ Cp * ε ^ 2)
        linarith only [htail_le, h4a, h4b, show (K * ε + Cp * ε ^ 2) * (va - w) = K * ε * (va - w) + Cp * ε ^ 2 * (va - w) by ring]
      have ht1 := abs_sub
        (v * ((br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) - K * ((M.F v - M.F w) / 2)) + (v - w) * K * ((M.F v - M.F w) / 2))
        (∫ u in w..v, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)))
      have ht2 := abs_add_le
        (v * ((br_Ah M v ^ (M.n - 1) - A ^ (M.n - 1)) - K * ((M.F v - M.F w) / 2)))
        ((v - w) * K * ((M.F v - M.F w) / 2))
      dsimp [C₃]; linarith only [ht1, ht2, h1, h2, h3,
        show (4 * K / fmin + 2 * Cp) * ε ^ 2 = Cp * ε ^ 2 + (2 * K / fmin) * ε ^ 2 + (2 * K / fmin + Cp) * ε ^ 2 by ring])
  have hval : (w * K / 2) * (2 : ℝ) ^ 2 / 2 = w * K := by ring
  rwa [hval] at h

private lemma slackDev_P4_tendsto (M : Market) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let A := slackA M ρ₁ ρ₂
    Tendsto (fun ε => ((∫ u in w..slackV2 M ρ₁ ρ₂ ε, (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) +
        ∫ u in slackV2 M ρ₁ ρ₂ ε..slackVa M ρ₁ ρ₂ ε,
          (br_Ah M u ^ (M.n - 1) - (slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1))) / ε ^ 2)
      (𝓝[>] 0) (nhds (((M.n : ℝ) - 1) * A ^ (M.n - 2) / (2 * M.f w))) := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  obtain ⟨_, _, hv2_lim, hva_lim⟩ := slackDev_coord_limits M hρ1_0 hρ12 hρ2_a
  set w := slackW M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set K := ((M.n : ℝ) - 1) * A ^ (M.n - 2)
  have hApos : 0 < A := by linarith [hb.2.2.2.2.1]
  have hKpos : 0 < K := mul_pos M.n_sub_one_pos_real (pow_pos hApos _)
  obtain ⟨Cp, hCp, hp_bnd⟩ := pow_first_order_bound (M.n - 1) A
  have hn1c : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega)]; simp
  have hn2c : M.n - 1 - 1 = M.n - 2 := by omega
  have hA_br : A = br_Ah M w := hb.2.2.2.2.2.2.1
  have hqFw : slackQw M ρ₁ ρ₂ + M.F w = A := hb.2.2.2.2.2.2.2.2
  have hP4a : Tendsto (fun ε => (∫ u in w..slackV2 M ρ₁ ρ₂ ε,
      (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))) / ε ^ 2) (𝓝[>] 0) (nhds (K / (4 * M.f w))) := by
    have h := quad_F_dv_tendsto M hws.1 (half_pos hKpos) zero_lt_one hCp false
      (x := fun _ => w) (y := slackV2 M ρ₁ ρ₂) (φ := fun _ u => br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1))
      tendsto_const_nhds hv2_lim
      ((tendsto_const_nhds (x := (1 : ℝ))).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
        have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
        rw [hc.2.2.2.2.2.2.2.2.2.2.2.1]; field_simp [hε.1.ne']; ring))
      (by
        filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
        have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
        have hv2_1 : slackV2 M ρ₁ ρ₂ ε ≤ 1 := by linarith [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]
        have hAc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1)) (Icc w (slackV2 M ρ₁ ρ₂ ε)) := by
          unfold br_Ah; exact ((continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hws.1.1.le hv2_1))).div_const 2).pow _
        exact ⟨hws.1.1.le, hc.2.2.2.2.1.le, hv2_1, hAc.sub continuousOn_const⟩)
      (by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hεmax (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε
        have hε' : ε ∈ Ioo 0 (slackEpsMax M ρ₁ ρ₂) := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
        have hε4 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε'.1 hε'.2
        have hv2_1 : slackV2 M ρ₁ ρ₂ ε ≤ 1 := by linarith [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1]
        intro u hu
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hum : u ∈ Icc M.a 1 := ⟨le_trans hws.1.1.le hu.1, le_trans hu.2 hv2_1⟩
        have hFu1 : M.F w ≤ M.F u := M.F_strictMonoOn.monotoneOn (Ioo_subset_Icc_self hws.1) hum hu.1
        have hFu2 : M.F u ≤ M.F (slackV2 M ρ₁ ρ₂ ε) := M.F_strictMonoOn.monotoneOn hum ⟨by linarith [hws.1.1, hc.2.2.2.2.1], hv2_1⟩ hu.2
        have hFv2 : M.F (slackV2 M ρ₁ ρ₂ ε) = M.F w + ε := hc.2.2.2.2.2.2.2.2.2.2.2.1
        have hdnn : 0 ≤ (M.F u - M.F w) / 2 := by linarith
        have hdle : (M.F u - M.F w) / 2 ≤ ε := by linarith [hFv2, hFu2]
        have hp := hp_bnd ((M.F u - M.F w) / 2) (by rw [abs_of_nonneg hdnn]; linarith [hdle, hε4])
        rw [hn1c, hn2c, show A + (M.F u - M.F w) / 2 = br_Ah M u by rw [hA_br]; unfold br_Ah; ring] at hp
        have heq : (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1)) - K / 2 * (M.F u - M.F w) =
            br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((M.F u - M.F w) / 2) := by dsimp [K]; ring
        rw [heq]; exact le_trans hp (mul_le_mul_of_nonneg_left (by nlinarith only [hdnn, hdle]) hCp))
    have hval : K / 2 * (1 : ℝ) ^ 2 / (2 * M.f w) = K / (4 * M.f w) := by ring
    rwa [hval] at h
  have hP4b : Tendsto (fun ε => (∫ u in slackV2 M ρ₁ ρ₂ ε..slackVa M ρ₁ ρ₂ ε,
      (br_Ah M u ^ (M.n - 1) - (slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1))) / ε ^ 2)
      (𝓝[>] 0) (nhds (K / (4 * M.f w))) := by
    have h := quad_F_dv_tendsto M hws.1 (half_pos hKpos) zero_lt_one (by positivity : 0 ≤ 2 * Cp) true
      (x := slackV2 M ρ₁ ρ₂) (y := slackVa M ρ₁ ρ₂)
      (φ := fun ε u => br_Ah M u ^ (M.n - 1) - (slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1))
      hv2_lim hva_lim
      ((tendsto_const_nhds (x := (1 : ℝ))).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
        have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
        rw [hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.1]; field_simp [hε.1.ne']; ring))
      (by
        filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
        have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε.1 hε.2
        have hv2a : M.a ≤ slackV2 M ρ₁ ρ₂ ε := by linarith [hws.1.1, hc.2.2.2.2.1]
        have hv2_va : slackV2 M ρ₁ ρ₂ ε ≤ slackVa M ρ₁ ρ₂ ε := (lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1).le
        have hFc := M.F_continuousOn.mono (Icc_subset_Icc hv2a hc.2.2.2.2.2.2.2.1.le)
        have hAc : ContinuousOn (fun u => br_Ah M u ^ (M.n - 1)) (Icc (slackV2 M ρ₁ ρ₂ ε) (slackVa M ρ₁ ρ₂ ε)) := by
          unfold br_Ah; exact ((continuousOn_const.add hFc).div_const 2).pow _
        exact ⟨hv2a, hv2_va, hc.2.2.2.2.2.2.2.1.le, hAc.sub ((continuousOn_const.add hFc).pow _)⟩)
      (by
        filter_upwards [Ioo_mem_nhdsGT (lt_min hεmax (by norm_num : (0 : ℝ) < 1 / 4))] with ε hε
        have hε' : ε ∈ Ioo 0 (slackEpsMax M ρ₁ ρ₂) := ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
        have hε4 : ε < 1 / 4 := lt_of_lt_of_le hε.2 (min_le_right _ _)
        have hc := slackDev_coords M hρ1_0 hρ12 hρ2_a hε'.1 hε'.2
        have hv2a : M.a ≤ slackV2 M ρ₁ ρ₂ ε := by linarith [hws.1.1, hc.2.2.2.2.1]
        have hv2_va : slackV2 M ρ₁ ρ₂ ε < slackVa M ρ₁ ρ₂ ε := lt_trans hc.2.2.2.2.2.1 hc.2.2.2.2.2.2.1
        have hFv2 : M.F (slackV2 M ρ₁ ρ₂ ε) = M.F w + ε := hc.2.2.2.2.2.2.2.2.2.2.2.1
        have hFva : M.F (slackVa M ρ₁ ρ₂ ε) = M.F w + 2 * ε := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
        intro u hu
        simp only [↓reduceIte]
        have hum : u ∈ Icc M.a 1 := ⟨le_trans hv2a hu.1, le_trans hu.2 hc.2.2.2.2.2.2.2.1.le⟩
        have hFu1 : M.F (slackV2 M ρ₁ ρ₂ ε) ≤ M.F u := M.F_strictMonoOn.monotoneOn ⟨hv2a, by linarith [hv2_va, hc.2.2.2.2.2.2.2.1]⟩ hum hu.1
        have hFu2 : M.F u ≤ M.F (slackVa M ρ₁ ρ₂ ε) := M.F_strictMonoOn.monotoneOn hum ⟨le_trans hv2a hv2_va.le, hc.2.2.2.2.2.2.2.1.le⟩ hu.2
        have hd1_nn : 0 ≤ (M.F u - M.F w) / 2 := by linarith [hFv2, hFu1, hε.1]
        have hd1_le : (M.F u - M.F w) / 2 ≤ ε := by linarith [hFva, hFu2]
        have hd2_nn : 0 ≤ M.F u - M.F w - ε := by linarith [hFv2, hFu1]
        have hd2_le : M.F u - M.F w - ε ≤ ε := by linarith [hFva, hFu2]
        have hp1 := hp_bnd ((M.F u - M.F w) / 2) (by rw [abs_of_nonneg hd1_nn]; linarith [hd1_le, hε4])
        have hp2 := hp_bnd (M.F u - M.F w - ε) (by rw [abs_of_nonneg hd2_nn]; linarith [hd2_le, hε4])
        rw [hn1c, hn2c, show A + (M.F u - M.F w) / 2 = br_Ah M u by rw [hA_br]; unfold br_Ah; ring] at hp1
        rw [hn1c, hn2c, show A + (M.F u - M.F w - ε) = slackQa M ρ₁ ρ₂ ε + M.F u by unfold slackQa; linarith [hqFw]] at hp2
        have hsplit : (br_Ah M u ^ (M.n - 1) - (slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1)) -
            K / 2 * (M.F (slackVa M ρ₁ ρ₂ ε) - M.F u) =
            (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((M.F u - M.F w) / 2)) -
            ((slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * (M.F u - M.F w - ε)) := by
          rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.1]; dsimp [K]; ring
        rw [hsplit]
        have h1 : |br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((M.F u - M.F w) / 2)| ≤ Cp * ε ^ 2 :=
          le_trans hp1 (mul_le_mul_of_nonneg_left (by nlinarith [hd1_nn, hd1_le]) hCp)
        have h2 : |(slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * (M.F u - M.F w - ε)| ≤ Cp * ε ^ 2 :=
          le_trans hp2 (mul_le_mul_of_nonneg_left (by nlinarith [hd2_nn, hd2_le]) hCp)
        linarith only [abs_sub
          (br_Ah M u ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * ((M.F u - M.F w) / 2))
          ((slackQa M ρ₁ ρ₂ ε + M.F u) ^ (M.n - 1) - A ^ (M.n - 1) - ((M.n : ℝ) - 1) * A ^ (M.n - 2) * (M.F u - M.F w - ε)), h1, h2])
    have hval : K / 2 * (1 : ℝ) ^ 2 / (2 * M.f w) = K / (4 * M.f w) := by ring
    rwa [hval] at h
  have hsum := hP4a.add hP4b
  have hval : K / (4 * M.f w) + K / (4 * M.f w) = K / (2 * M.f w) := by ring
  rw [hval] at hsum
  exact hsum.congr (fun ε => by ring)

/-- Quadratic limit of the Section 4 revenue gain `(R_dev(ε) - R_base) / ε²`. -/
private lemma slackDev_revGain_tendsto (M : Market) (hm : M.m = 2) {ρ₁ ρ₂ : ℝ}
    (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    Tendsto (fun ε =>
      (sellerRev M (slackDevMech M ρ₁ ρ₂ ε) (slackDevVisit M ρ₁ ρ₂ ε) (seller0 M) -
        sellerRev M (SPA ρ₁ hρ1_0 (by linarith [M.ha1])) (asymBaseVisit M w) (seller0 M)) / ε ^ 2)
      (𝓝[>] 0)
      (nhds (((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (1 - q) ^ (M.n - 1))) := by
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  obtain ⟨_, hα_lim, _, _⟩ := slackDev_coord_limits M hρ1_0 hρ12 hρ2_a
  set w := slackW M ρ₁ ρ₂
  set q := slackQw M ρ₁ ρ₂
  set A := slackA M ρ₁ ρ₂
  set K := ((M.n : ℝ) - 1) * A ^ (M.n - 2)
  have hP1 := slackDev_P1_tendsto M hρ1_0 hρ12 hρ2_a
  have hP2 := slackDev_P2_tendsto M hρ1_0 hρ12 hρ2_a
  have hP3 := slackDev_P3_tendsto M hρ1_0 hρ12 hρ2_a
  have hP4 := slackDev_P4_tendsto M hρ1_0 hρ12 hρ2_a
  have hFα_lim : Tendsto (fun ε => M.F (slackAlpha M ρ₁ ρ₂ ε)) (𝓝[>] 0) (nhds (M.F w)) :=
    (M.F_continuousOn.continuousAt (Icc_mem_nhds hws.1.1 hws.1.2)).tendsto.comp hα_lim
  have hqa_lim : Tendsto (slackQa M ρ₁ ρ₂) (𝓝[>] 0) (nhds q) := by
    have h : Tendsto (fun ε : ℝ => q - ε) (𝓝[>] 0) (nhds (q - 0)) :=
      tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    rw [sub_zero] at h
    exact h.congr (fun ε => rfl)
  have htot := (((hFα_lim.mul hP1).add hP2).sub (hP3.const_mul (1 / 2 : ℝ))).add (hqa_lim.mul hP4) |>.const_mul (M.n : ℝ)
  have hlim_val : (M.n : ℝ) * (M.F w * (K / (2 * M.f w)) + w * K / 2 - 1 / 2 * (w * K) + q * (K / (2 * M.f w))) =
      ((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (1 - q) ^ (M.n - 1) := by
    have hpowA : A ^ (M.n - 2) * A = (1 - q) ^ (M.n - 1) := by
      have hn2 : M.n - 2 + 1 = M.n - 1 := by have := M.hn; omega
      change A ^ (M.n - 2) * A = A ^ (M.n - 1)
      rw [← pow_succ, hn2]
    have hFq : M.F w + q = A := by linarith [hb.2.2.2.2.2.2.2.2]
    dsimp [K]
    calc (M.n : ℝ) * (M.F w * (((M.n : ℝ) - 1) * A ^ (M.n - 2) / (2 * M.f w)) +
            w * (((M.n : ℝ) - 1) * A ^ (M.n - 2)) / 2 - 1 / 2 * (w * (((M.n : ℝ) - 1) * A ^ (M.n - 2))) +
            q * (((M.n : ℝ) - 1) * A ^ (M.n - 2) / (2 * M.f w)))
        = ((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (A ^ (M.n - 2) * (M.F w + q)) := by ring
      _ = ((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (A ^ (M.n - 2) * A) := by rw [hFq]
      _ = ((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (1 - q) ^ (M.n - 1) := by rw [hpowA]
  rw [hlim_val] at htot
  refine htot.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hεmax] with ε hε
  rw [slackDev_revGain_eq M hm hρ1_0 hρ12 hρ2_a hε.1 hε.2]; ring

/-- **Item 4b (Cor. R5.3 / Prop. R5.2 — Finite-`n` Impossibility of Asymmetric Slack-Reserve SPAs
in Covered Duopoly)**:
Suppose `M.m = 2`, `M.n ≥ 2`, `0 < M.a`, and `0 ≤ ρ₁ < ρ₂ < M.a`. Then:
1. The unique baseline cutoff `w* = slackW M ρ₁ ρ₂` is strictly interior (`w* ∈ (M.a, 1)`) and
   `asymBaseVisit M w*` is `IsSR` for `(SPA ρ₁, SPA ρ₂)` (and unique in `effDist` by `prop1_effDist_unique`).
2. For every `ε ∈ (0, slackEpsMax M ρ₁ ρ₂)`, the explicit single-pool mechanism
   `slackDevMech M ρ₁ ρ₂ ε = (r₁(ε), {(α(ε), β(ε))})` straddling `w*` (`ρ₁ < r₁(ε) < ρ₂ < M.a < α(ε) < w* < β(ε) < 1`)
   has `slackDevVisit M ρ₁ ρ₂ ε` as an `IsSR` continuation (unique in `effDist` by `prop2_uniqueness`).
3. Seller 0's revenue gain satisfies
   `(R_dev(ε) - R_base) / ε² → (n(n-1) / (2 f(w*))) * (1 - q*)^(n-1) > 0` as `ε → 0⁺`.
4. Consequently, `(SPA ρ₁, SPA ρ₂)` is NOT an equilibrium of `Γ` (`HasProfitableDeviation`). -/
theorem cor_asym_slack_zero (M : Market) (hm : M.m = 2) (_ha : 0 < M.a)
    {ρ₁ ρ₂ : ℝ} (hρ1_0 : 0 ≤ ρ₁) (hρ12 : ρ₁ < ρ₂) (hρ2_a : ρ₂ < M.a) :
    let w := slackW M ρ₁ ρ₂
    let q := slackQw M ρ₁ ρ₂
    let prof := duopolySPAProfile M ρ₁ ρ₂ hρ1_0 (by linarith [M.ha1]) (by linarith) (by linarith [M.ha1])
    w ∈ Ioo M.a 1 ∧
    IsSR M prof (asymBaseVisit M w) ∧
    (∀ᶠ ε in 𝓝[>] 0,
      IsSR M (fun j => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε else prof j)
        (slackDevVisit M ρ₁ ρ₂ ε) ∧
      sellerRev M (SPA ρ₁ hρ1_0 (by linarith [M.ha1])) (asymBaseVisit M w) (seller0 M) <
        sellerRev M (slackDevMech M ρ₁ ρ₂ ε) (slackDevVisit M ρ₁ ρ₂ ε) (seller0 M)) ∧
    Tendsto (fun ε =>
      (sellerRev M (slackDevMech M ρ₁ ρ₂ ε) (slackDevVisit M ρ₁ ρ₂ ε) (seller0 M) -
        sellerRev M (SPA ρ₁ hρ1_0 (by linarith [M.ha1])) (asymBaseVisit M w) (seller0 M)) / ε ^ 2)
      (𝓝[>] 0)
      (nhds (((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (1 - q) ^ (M.n - 1))) ∧
    HasProfitableDeviation M prof := by
  intro w q prof
  have hws := slackW_spec M hρ1_0 hρ12 hρ2_a
  have hb := slackQw_A_bounds M hρ1_0 hρ12 hρ2_a
  have hεmax := slackEpsMax_pos M hρ1_0 hρ12 hρ2_a
  have hSR_base : IsSR M prof (asymBaseVisit M w) := slackBase_isSR M hm hρ1_0 hρ12 hρ2_a
  have hlim := slackDev_revGain_tendsto M hm hρ1_0 hρ12 hρ2_a
  have hfw : 0 < M.f w := M.hf_pos w (Ioo_subset_Icc_self hws.1)
  have hLpos : 0 < ((M.n : ℝ) * ((M.n : ℝ) - 1) / (2 * M.f w)) * (1 - q) ^ (M.n - 1) := by
    have hn := M.n_pos_real; have hn1 := M.n_sub_one_pos_real
    have h1q : 0 < 1 - q := by linarith [hb.2.2.2.1]
    positivity
  have hprof_eq : ∀ ε, (fun j => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε else prof j) =
      (fun j => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε else SPA ρ₂ (by linarith) (by linarith [M.ha1])) := by
    intro ε; funext j; dsimp [prof]; unfold duopolySPAProfile; split_ifs <;> rfl
  have hev : ∀ᶠ ε in 𝓝[>] 0,
      IsSR M (fun j => if j = seller0 M then slackDevMech M ρ₁ ρ₂ ε else prof j)
        (slackDevVisit M ρ₁ ρ₂ ε) ∧
      sellerRev M (SPA ρ₁ hρ1_0 (by linarith [M.ha1])) (asymBaseVisit M w) (seller0 M) <
        sellerRev M (slackDevMech M ρ₁ ρ₂ ε) (slackDevVisit M ρ₁ ρ₂ ε) (seller0 M) := by
    filter_upwards [Ioo_mem_nhdsGT hεmax, hlim.eventually (Ioi_mem_nhds hLpos)] with ε hε hpos
    rw [hprof_eq ε]
    refine ⟨slackDev_isSR M hm hρ1_0 hρ12 hρ2_a hε.1 hε.2, ?_⟩
    have hdiff := (div_pos_iff_of_pos_right (sq_pos_of_pos hε.1)).mp hpos
    linarith
  have hdev : HasProfitableDeviation M prof := by
    obtain ⟨ε, hε⟩ := hev.exists
    refine ⟨seller0 M, slackDevMech M ρ₁ ρ₂ ε, asymBaseVisit M w, slackDevVisit M ρ₁ ρ₂ ε, hSR_base, hε.1, ?_⟩
    simpa [prof, duopolySPAProfile] using hε.2
  exact ⟨hws.1, hSR_base, hev, hlim, hdev⟩

end Section4

/-! ==========================================================================
    SECTION 5: Unconditional Large-`n` Duopoly SPA Impossibility (Item 1)
    - Block 5A: Prop. S1.1 (`prop_dRH_exact`, `prop_dRH_asym_limit`)
    - Block 5B: Theorem S1.4 (`thm_duopoly_compact`)
    - Block 5C: Theorem R1.4(i) (`thm_duopoly_uncond_part1`, `thm_duopoly_uncond_a0`)
    - Block 5D: Theorem R1.4(ii) (`thm_duopoly_uncond_part2`)
    ========================================================================== -/

section Section5

open Filter Topology Set MeasureTheory

/-- Exact seller-`H` revenue expression on `[w, 1]` for duopoly `(SPA r_L, SPA r_H)`
with cutoff `w ∈ [max r_H M.a, 1]` (covering both `r_L < r_H` and `r_L = r_H`). -/
noncomputable def duopolyRH_expr (M : Market) (n : ℕ) (rH w : ℝ) : ℝ :=
  (n : ℝ) * rH * ((1 - M.F w) / 2) * br_Ah M w ^ (n - 1) +
  (n : ℝ) * ((n : ℝ) - 1) *
    ∫ u in w..1, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)

/-- Dimensionless cutoff overshoot `I_n = (n - 1)(w - r_H)`. -/
noncomputable def duopolyIn (n : ℕ) (rH w : ℝ) : ℝ :=
  ((n : ℝ) - 1) * (w - rH)

/-- Dimensionless lower-tail integral `J_n = (n - 1) ∫_{r_L}^w (F_L(v; w) / A(w))^(n - 2) dv`. -/
noncomputable def duopolyJn (M : Market) (rL : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ((n : ℝ) - 1) * ∫ v in rL..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 2)

/-- Explicit 1D parametrization `w ↦ r_H(w; r_L) = w - (∫_{r_L}^w F_L(v; w)^(n-1) dv) / A(w)^(n-1)`. -/
noncomputable def duopolyRofW (M : Market) (rL : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  w - (∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1)) / br_Ah M w ^ (n - 1)

open scoped Classical in
/-- Unique interior cutoff `w(r_H; r_L) ∈ (max r_H M.a, 1)` solving `br_cutoffPhi M r_L r_H n w = 0`. -/
noncomputable def duopolyWofR (M : Market) (rL : ℝ) (n : ℕ) (rH : ℝ) : ℝ :=
  if h : ∃ w ∈ Ioo (max rH M.a) 1, br_cutoffPhi M rL rH n w = 0
  then h.choose else (M.a + 1) / 2

/-- Helper: `br_Ah M` is positive and `≤ 1` on `[0, 1]`, and strictly positive everywhere on `[0, 1]`. -/
private lemma br_Ah_bounds (M : Market) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 / 2 ≤ br_Ah M v ∧ br_Ah M v ≤ 1 := by
  have hF := br_F_mem_Icc_zero_one M ⟨hv0, hv1⟩
  unfold br_Ah; constructor <;> linarith [hF.1, hF.2]

private lemma br_Ah_pos (M : Market) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : 0 < br_Ah M v := by
  linarith [(br_Ah_bounds M hv0 hv1).1]

private lemma br_Ah_hasDerivAt (M : Market) {v : ℝ} (hv : v ∈ Ioo M.a 1) :
    HasDerivAt (br_Ah M) (M.f v / 2) v := by
  unfold br_Ah
  simpa using ((M.hF_deriv_open v hv).const_add (1 : ℝ)).div_const 2

private lemma br_Ah_continuousOn (M : Market) : ContinuousOn (br_Ah M) (Icc 0 1) := by
  unfold br_Ah; exact (continuousOn_const.add (br_F_continuousOn_zero_one M)).div_const 2

/-- Exact seller-`H` revenue identity (via two 1D FTC steps, zero Fubini) for ANY `0 ≤ r_H < 1`
and ANY cutoff `w ∈ [max r_H M.a, 1]`. -/
private lemma duopolyRH_exact (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rH w : ℝ} (hrH0 : 0 ≤ rH) (hrH1 : rH < 1) (hw_rH : rH ≤ w) (hw_a : M.a ≤ w) (hw1 : w ≤ 1) :
    let Mn := M.br_atN n
    sellerRev Mn (br_spa rH) (asymBaseVisit Mn w) (rivalIdx Mn) = duopolyRH_expr M n rH w := by
  intro Mn
  have hMn_m : Mn.m = 2 := hm
  have hMn_n : Mn.n = n := M.br_atN_n hn
  have hMn_F : Mn.F = M.F := rfl
  have hMn_f : Mn.f = M.f := rfl
  have hMn_a : Mn.a = M.a := rfl
  have hMn_Ah : br_Ah Mn = br_Ah M := rfl
  have hriv_ne : rivalIdx Mn ≠ seller0 Mn := rivalIdx_ne_seller0 Mn
  have hw0 : 0 ≤ w := le_trans hrH0 hw_rH
  set θ := asymBaseVisit Mn w
  have hA_cont : ContinuousOn (br_Ah M) (Icc 0 1) := br_Ah_continuousOn M
  have hAn1_cont : ContinuousOn (fun u => br_Ah M u ^ (n - 1)) (Icc 0 1) := hA_cont.pow (n - 1)
  have hsurp_H : ∀ v ∈ Icc w 1,
      surplus Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) v =
        (w - rH) * br_Ah M w ^ (n - 1) + ∫ u in w..v, br_Ah M u ^ (n - 1) := by
    intro v hv
    have hv0 : 0 ≤ v := le_trans hw0 hv.1
    have h1_rH : IntervalIntegrable (alloc Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn))) volume 0 rH ∧
        surplus Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) rH = 0 := by
      have h := br_surplus_step Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) hrH0 (br_surplus_zero _ _ _).1
        (φ := fun _ => 0) continuousOn_const
        (fun u hu => by rw [br_alloc_spa Mn hrH0 hrH1.le]; simp [hu.2])
      rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h
    have h1_w : IntervalIntegrable (alloc Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn))) volume 0 w ∧
        surplus Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) w = (w - rH) * br_Ah M w ^ (n - 1) := by
      have h := br_surplus_step Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) hw_rH h1_rH.1
        (φ := fun _ => br_Ah M w ^ (n - 1)) continuousOn_const
        (fun u hu => by
          rw [br_alloc_spa Mn hrH0 hrH1.le, ite_eq_right (not_lt.mpr hu.1.le),
            (br_effDist_asymBase Mn hMn_m hw0 hw1 (le_trans hrH0 hu.1.le) (le_trans hu.2.le hw1)).2 _ hriv_ne,
            ite_eq_left hu.2.le, hMn_n, hMn_Ah])
      rw [h1_rH.2, zero_add, intervalIntegral.integral_const, smul_eq_mul] at h; exact h
    have h1_v := br_surplus_step Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) hv.1 h1_w.1
      (hAn1_cont.mono (Icc_subset_Icc hw0 hv.2))
      (fun u hu => by
        rw [br_alloc_spa Mn hrH0 hrH1.le, ite_eq_right (not_lt.mpr (le_trans hw_rH hu.1.le)),
          (br_effDist_asymBase Mn hMn_m hw0 hw1 (le_trans hw0 hu.1.le) (le_trans hu.2.le hv.2)).2 _ hriv_ne,
          ite_eq_right (not_le.mpr hu.1), hMn_n, hMn_Ah])
    rw [h1_w.2] at h1_v; exact h1_v.2
  -- Evaluate `sellerRev` by splitting at `w`
  let integrand : ℝ → ℝ := fun v =>
    payment Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) v * θ.θ (rivalIdx Mn) v * Mn.f v
  have hint_lo : ∀ v ∈ Ioo M.a w, integrand v = 0 := by
    intro v hv
    have hθ : θ.θ (rivalIdx Mn) v = 0 := by
      dsimp [θ]; unfold asymBaseVisit
      rw [br_visit_rival Mn hMn_m _ _ _ _ hriv_ne, ite_eq_left hv.2.le]; ring
    dsimp [integrand]; rw [hθ]; ring
  have hint_hi : ∀ v ∈ Ioo w 1, integrand v =
      (v * br_Ah M v ^ (n - 1) - (w - rH) * br_Ah M w ^ (n - 1) -
        ∫ u in w..v, br_Ah M u ^ (n - 1)) * (M.f v / 2) := by
    intro v hv
    have hv0 : 0 ≤ v := le_trans hw0 hv.1.le
    have hθ : θ.θ (rivalIdx Mn) v = 1 / 2 := by
      dsimp [θ]; unfold asymBaseVisit
      rw [br_visit_rival Mn hMn_m _ _ _ _ hriv_ne, ite_eq_right (not_le.mpr hv.1)]; ring
    have hall : alloc Mn (br_spa rH) (effDist Mn θ (rivalIdx Mn)) v = br_Ah M v ^ (n - 1) := by
      rw [br_alloc_spa Mn hrH0 hrH1.le, ite_eq_right (not_lt.mpr (le_trans hw_rH hv.1.le)),
        (br_effDist_asymBase Mn hMn_m hw0 hw1 hv0 hv.2.le).2 _ hriv_ne,
        ite_eq_right (not_le.mpr hv.1), hMn_n, hMn_Ah]
    dsimp [integrand]; unfold payment
    rw [hθ, hall, hsurp_H v ⟨hv.1.le, hv.2.le⟩, hMn_f]; ring
  have hprim_c : ContinuousOn (fun v => ∫ u in w..v, br_Ah M u ^ (n - 1)) (Icc w 1) :=
    continuousOn_primitive_Icc hw1 (hAn1_cont.mono (Icc_subset_Icc hw0 le_rfl))
  have hhi_cont : ContinuousOn (fun v =>
      (v * br_Ah M v ^ (n - 1) - (w - rH) * br_Ah M w ^ (n - 1) -
        ∫ u in w..v, br_Ah M u ^ (n - 1)) * (M.f v / 2)) (Icc w 1) :=
    (((continuousOn_id.mul (hAn1_cont.mono (Icc_subset_Icc hw0 le_rfl))).sub continuousOn_const).sub hprim_c).mul
      ((M.hf_cont.mono (Icc_subset_Icc hw_a le_rfl)).div_const 2)
  have hI1 : IntervalIntegrable integrand volume M.a w := by
    rw [intervalIntegrable_congr_Ioo hw_a hint_lo]; exact intervalIntegrable_const
  have hI2 : IntervalIntegrable integrand volume w 1 := by
    rw [intervalIntegrable_congr_Ioo hw1 hint_hi]
    exact (hhi_cont.mono (by rw [uIcc_of_le hw1])).intervalIntegrable
  have hrev_eq : sellerRev Mn (br_spa rH) θ (rivalIdx Mn) =
      (n : ℝ) * ∫ v in w..1,
        (v * br_Ah M v ^ (n - 1) - (w - rH) * br_Ah M w ^ (n - 1) -
          ∫ u in w..v, br_Ah M u ^ (n - 1)) * (M.f v / 2) := by
    unfold sellerRev; rw [hMn_n, hMn_a]
    change (n : ℝ) * ∫ v in M.a..1, integrand v = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hI1 hI2,
      intervalIntegral_congr_Ioo hw_a hint_lo, intervalIntegral.integral_zero, zero_add,
      intervalIntegral_congr_Ioo hw1 hint_hi]
  rw [hrev_eq]
  unfold duopolyRH_expr
  by_cases hweq : w = 1
  · subst hweq; simp [M.hF_1]
  have hw_lt1 : w < 1 := lt_of_le_of_ne hw1 hweq
  have hfc_w1 : ContinuousOn M.f (Icc w 1) := M.hf_cont.mono (Icc_subset_Icc hw_a le_rfl)
  have hAc_w1 : ContinuousOn (br_Ah M) (Icc w 1) := hA_cont.mono (Icc_subset_Icc hw0 le_rfl)
  have hAn1_w1 : ContinuousOn (fun v => br_Ah M v ^ (n - 1)) (Icc w 1) := hAn1_cont.mono (Icc_subset_Icc hw0 le_rfl)
  have hAn2_w1 : ContinuousOn (fun v => br_Ah M v ^ (n - 2)) (Icc w 1) := hAc_w1.pow (n - 2)
  have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hn2c : n - 1 - 1 = n - 2 := by omega
  have hA1 : br_Ah M 1 = 1 := by unfold br_Ah; rw [M.hF_1]; ring
  -- FTC #1: G(v) = (1 - A(v)) * ∫_w^v A(u)^(n-1) du
  have hG_deriv : ∀ v ∈ Ioo w 1, HasDerivAt
      (fun t => (1 - br_Ah M t) * ∫ u in w..t, br_Ah M u ^ (n - 1))
      (-(M.f v / 2) * (∫ u in w..v, br_Ah M u ^ (n - 1)) + (1 - br_Ah M v) * br_Ah M v ^ (n - 1)) v := by
    intro v hv
    have hA_d : HasDerivAt (fun t => 1 - br_Ah M t) (-(M.f v / 2)) v := by
      simpa using (br_Ah_hasDerivAt M ⟨lt_of_le_of_lt hw_a hv.1, hv.2⟩).const_sub (1 : ℝ)
    have hI_d : HasDerivAt (fun t => ∫ u in w..t, br_Ah M u ^ (n - 1)) (br_Ah M v ^ (n - 1)) v := by
      apply intervalIntegral.integral_hasDerivAt_right
      · exact (hAn1_cont.mono (by rw [uIcc_of_le hv.1.le]; exact Icc_subset_Icc hw0 hv.2.le)).intervalIntegrable
      · exact (hAn1_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v
          ⟨lt_of_le_of_lt hw0 hv.1, hv.2⟩
      · exact hAn1_cont.continuousAt (Icc_mem_nhds (lt_of_le_of_lt hw0 hv.1) hv.2)
    simpa using hA_d.fun_mul hI_d
  have hG_ftc : ∫ v in w..1,
      (-(M.f v / 2) * (∫ u in w..v, br_Ah M u ^ (n - 1)) + (1 - br_Ah M v) * br_Ah M v ^ (n - 1)) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw1
      ((continuousOn_const.sub hAc_w1).mul hprim_c) hG_deriv
      ((((hfc_w1.div_const 2).neg.mul hprim_c).add ((continuousOn_const.sub hAc_w1).mul hAn1_w1)).mono
        (by rw [uIcc_of_le hw1])).intervalIntegrable
    rw [h]; simp only [Pi.mul_apply, Pi.sub_apply]
    rw [hA1, sub_self, zero_mul, intervalIntegral.integral_same, mul_zero, sub_self]
  -- FTC #2: H(v) = v * (1 - A(v)) * A(v)^(n-1)
  have hH_deriv : ∀ v ∈ Ioo w 1, HasDerivAt
      (fun t => t * (1 - br_Ah M t) * br_Ah M t ^ (n - 1))
      ((1 - br_Ah M v) * br_Ah M v ^ (n - 1) - v * br_Ah M v ^ (n - 1) * (M.f v / 2) +
        ((n : ℝ) - 1) * v * (1 - br_Ah M v) * br_Ah M v ^ (n - 2) * (M.f v / 2)) v := by
    intro v hv
    have hdA := br_Ah_hasDerivAt M ⟨lt_of_le_of_lt hw_a hv.1, hv.2⟩
    have h1 : HasDerivAt (fun t => t * (1 - br_Ah M t))
        (1 * (1 - br_Ah M v) + v * (-(M.f v / 2))) v :=
      (hasDerivAt_id v).fun_mul (by simpa using hdA.const_sub (1 : ℝ))
    have h2 : HasDerivAt (fun t => br_Ah M t ^ (n - 1))
        (((n : ℝ) - 1) * br_Ah M v ^ (n - 2) * (M.f v / 2)) v := by
      have h := hdA.pow (n - 1); rw [hn1c, hn2c] at h; exact h
    convert h1.fun_mul h2 using 1; ring
  have hH_ftc : ∫ v in w..1,
      ((1 - br_Ah M v) * br_Ah M v ^ (n - 1) - v * br_Ah M v ^ (n - 1) * (M.f v / 2) +
        ((n : ℝ) - 1) * v * (1 - br_Ah M v) * br_Ah M v ^ (n - 2) * (M.f v / 2)) =
      -w * (1 - br_Ah M w) * br_Ah M w ^ (n - 1) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw1
      ((continuousOn_id.mul (continuousOn_const.sub hAc_w1)).mul hAn1_w1) hH_deriv
      (((((continuousOn_const.sub hAc_w1).mul hAn1_w1).sub
        ((continuousOn_id.mul hAn1_w1).mul (hfc_w1.div_const 2))).add
        ((((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub hAc_w1)).mul hAn2_w1).mul
          (hfc_w1.div_const 2))).mono (by rw [uIcc_of_le hw1])).intervalIntegrable
    rw [h]; simp only [Pi.mul_apply, Pi.sub_apply, id_eq]; rw [hA1]; ring
  -- Combine constant piece + FTC #1 - FTC #2
  have hC_int : ∫ v in w..1, (-(w - rH) * br_Ah M w ^ (n - 1)) * (M.f v / 2) =
      -(w - rH) * br_Ah M w ^ (n - 1) * ((1 - M.F w) / 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      ← M.F_sub_eq_integral hw_a hw1 le_rfl, M.hF_1]
  have hInt_C : IntervalIntegrable (fun v => (-(w - rH) * br_Ah M w ^ (n - 1)) * (M.f v / 2)) volume w 1 :=
    ((continuousOn_const.mul (hfc_w1.div_const 2)).mono (by rw [uIcc_of_le hw1])).intervalIntegrable
  have hInt_G : IntervalIntegrable (fun v =>
      -(M.f v / 2) * (∫ u in w..v, br_Ah M u ^ (n - 1)) + (1 - br_Ah M v) * br_Ah M v ^ (n - 1)) volume w 1 :=
    ((((hfc_w1.div_const 2).neg.mul hprim_c).add ((continuousOn_const.sub hAc_w1).mul hAn1_w1)).mono
      (by rw [uIcc_of_le hw1])).intervalIntegrable
  have hInt_H : IntervalIntegrable (fun v =>
      (1 - br_Ah M v) * br_Ah M v ^ (n - 1) - v * br_Ah M v ^ (n - 1) * (M.f v / 2) +
        ((n : ℝ) - 1) * v * (1 - br_Ah M v) * br_Ah M v ^ (n - 2) * (M.f v / 2)) volume w 1 :=
    (((((continuousOn_const.sub hAc_w1).mul hAn1_w1).sub
      ((continuousOn_id.mul hAn1_w1).mul (hfc_w1.div_const 2))).add
      ((((continuousOn_const.mul continuousOn_id).mul (continuousOn_const.sub hAc_w1)).mul hAn2_w1).mul
        (hfc_w1.div_const 2))).mono (by rw [uIcc_of_le hw1])).intervalIntegrable
  have hInt_tail : IntervalIntegrable (fun u =>
      u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) volume w 1 :=
    ((((continuousOn_id.mul (continuousOn_const.sub hAc_w1)).mul hAn2_w1).mul (hfc_w1.div_const 2)).mono
      (by rw [uIcc_of_le hw1])).intervalIntegrable
  have hpt : ∀ v,
      (v * br_Ah M v ^ (n - 1) - (w - rH) * br_Ah M w ^ (n - 1) -
        ∫ u in w..v, br_Ah M u ^ (n - 1)) * (M.f v / 2) =
      ((-(w - rH) * br_Ah M w ^ (n - 1)) * (M.f v / 2) +
        (-(M.f v / 2) * (∫ u in w..v, br_Ah M u ^ (n - 1)) + (1 - br_Ah M v) * br_Ah M v ^ (n - 1)) -
        ((1 - br_Ah M v) * br_Ah M v ^ (n - 1) - v * br_Ah M v ^ (n - 1) * (M.f v / 2) +
          ((n : ℝ) - 1) * v * (1 - br_Ah M v) * br_Ah M v ^ (n - 2) * (M.f v / 2))) +
      ((n : ℝ) - 1) * (v * (1 - br_Ah M v) * br_Ah M v ^ (n - 2) * (M.f v / 2)) := fun v => by ring
  have hcomb : ∫ v in w..1,
      (v * br_Ah M v ^ (n - 1) - (w - rH) * br_Ah M w ^ (n - 1) -
        ∫ u in w..v, br_Ah M u ^ (n - 1)) * (M.f v / 2) =
      rH * ((1 - M.F w) / 2) * br_Ah M w ^ (n - 1) +
      ((n : ℝ) - 1) * ∫ u in w..1, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) := by
    rw [intervalIntegral.integral_congr (fun v _ => hpt v),
      intervalIntegral.integral_add ((hInt_C.add hInt_G).sub hInt_H) (hInt_tail.const_mul _),
      intervalIntegral.integral_sub (hInt_C.add hInt_G) hInt_H,
      intervalIntegral.integral_add hInt_C hInt_G,
      hC_int, hG_ftc, hH_ftc, intervalIntegral.integral_const_mul]
    have h1Aw : 1 - br_Ah M w = (1 - M.F w) / 2 := by unfold br_Ah; ring
    rw [h1Aw]; ring
  rw [hcomb]; ring

/-- Baseline `IsSR` for interior duopoly cutoff `w ∈ (max r_H M.a, 1)` solving `br_cutoffPhi = 0`. -/
private lemma duopoly_base_isSR_interior (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rL rH w : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (hrH1 : rH < 1)
    (hw_rH : rH < w) (hw_a : M.a < w) (hw1 : w < 1) (hphi : br_cutoffPhi M rL rH n w = 0) :
    let Mn := M.br_atN n
    IsSR Mn (duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le)
      (asymBaseVisit Mn w) := by
  intro Mn
  have hMn_m : Mn.m = 2 := hm
  have hMn_n : Mn.n = n := M.br_atN_n hn
  have hMn_F : Mn.F = M.F := rfl
  have hMn_Ah : br_Ah Mn = br_Ah M := rfl
  have hprof : duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le =
      (fun j => if j = seller0 Mn then br_spa rL else br_spa rH) := by
    funext j; unfold duopolySPAProfile; split_ifs
    · exact (br_spa_eq hrL0 (by linarith)).symm
    · exact (br_spa_eq (by linarith) hrH1.le).symm
  rw [hprof]
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hFLc : ContinuousOn (fun u => ((1 - M.F w) / 2 + M.F u) ^ (n - 1)) (Icc 0 1) :=
    (continuousOn_const.add hFc).pow _
  have hbal : ∫ u in rL..w, ((1 - M.F w) / 2 + M.F u) ^ (n - 1) = (w - rH) * br_Ah M w ^ (n - 1) := by
    unfold br_cutoffPhi at hphi; linarith
  have hFw1 : M.F w ≤ 1 := (M.F_mem_Icc ⟨hw_a.le, hw1.le⟩).2
  have hFL_nn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - M.F w) / 2 + M.F u := fun u hu => by
    linarith [(br_F_mem_Icc_zero_one M hu).1, hFw1]
  have hFL_le : ∀ u ∈ Icc (0 : ℝ) w, (1 - M.F w) / 2 + M.F u ≤ br_Ah M w := fun u hu => by
    have := br_F_monotoneOn_zero_one M ⟨hu.1, le_trans hu.2 hw1.le⟩ ⟨le_trans M.ha0 hw_a.le, hw1.le⟩ hu.2
    unfold br_Ah; linarith
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
  have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
  have hs := br_surplus_asymBase Mn hMn_m hrL0 hrLH hw_rH hw1.le hv0 hv.2
  rw [hMn_n, hMn_F, hMn_Ah] at hs
  by_cases hj : j = seller0 Mn
  · subst hj
    by_cases hk : k = seller0 Mn
    · subst hk; exact le_rfl
    · rw [duopoly_eq_rivalIdx hMn_m hk]; simp only [rivalIdx_ne_seller0 Mn, ↓reduceIte]
      rw [hs.1, hs.2 (rivalIdx Mn) (rivalIdx_ne_seller0 Mn)]
      by_cases hv_rL : v ≤ rL
      · rw [ite_eq_left hv_rL, ite_eq_left (by linarith : v ≤ rH)]
      · push Not at hv_rL
        by_cases hvw : v ≤ w
        · by_cases hv_rH : v ≤ rH
          · simp only [not_le.mpr hv_rL, hvw, hv_rH, ↓reduceIte]
            exact intervalIntegral.integral_nonneg hv_rL.le
              (fun u hu => pow_nonneg (hFL_nn u ⟨le_trans hrL0 hu.1, le_trans hu.2 hv.2⟩) _)
          · push Not at hv_rH
            rw [ite_eq_right (not_le.mpr hv_rL), ite_eq_left hvw, ite_eq_right (not_le.mpr hv_rH), ite_eq_left hvw]
            have hi1 : IntervalIntegrable (fun u => ((1 - M.F w) / 2 + M.F u) ^ (n - 1)) volume rL v :=
              (hFLc.mono (by rw [uIcc_of_le hv_rL.le]; exact Icc_subset_Icc hrL0 hv.2)).intervalIntegrable
            have hi2 : IntervalIntegrable (fun u => ((1 - M.F w) / 2 + M.F u) ^ (n - 1)) volume v w :=
              (hFLc.mono (by rw [uIcc_of_le hvw]; exact Icc_subset_Icc hv0 hw1.le)).intervalIntegrable
            have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
            have hle : ∫ u in v..w, ((1 - M.F w) / 2 + M.F u) ^ (n - 1) ≤ (w - v) * br_Ah M w ^ (n - 1) := by
              have hc : ∫ _ in v..w, br_Ah M w ^ (n - 1) ∂volume = (w - v) * br_Ah M w ^ (n - 1) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
              rw [← hc]
              exact intervalIntegral.integral_mono_on hvw hi2 intervalIntegrable_const
                (fun u hu => pow_le_pow_left₀ (hFL_nn u ⟨by linarith [hu.1], by linarith [hu.2, hw1]⟩)
                  (hFL_le u ⟨by linarith [hu.1], hu.2⟩) _)
            linarith [hsp, hbal, hle]
        · push Not at hvw
          rw [ite_eq_right (not_le.mpr hv_rL), ite_eq_right (not_le.mpr hvw),
            ite_eq_right (not_le.mpr (lt_trans hw_rH hvw)), ite_eq_right (not_le.mpr hvw), hbal]
  · have hjr := duopoly_eq_rivalIdx hMn_m hj; subst hjr
    by_cases hk : k = seller0 Mn
    · subst hk
      simp only [rivalIdx_ne_seller0 Mn, ↓reduceIte]
      rw [hs.1, hs.2 (rivalIdx Mn) (rivalIdx_ne_seller0 Mn)]
      have hvw : w < v := by
        by_contra hle; push Not at hle
        have hθ : (asymBaseVisit Mn w).θ (rivalIdx Mn) v = 0 := by
          unfold asymBaseVisit; rw [br_visit_rival Mn hMn_m _ _ _ _ (rivalIdx_ne_seller0 Mn), ite_eq_left hle]; ring
        linarith
      rw [ite_eq_right (not_le.mpr (by linarith : rL < v)), ite_eq_right (not_le.mpr hvw),
        ite_eq_right (not_le.mpr (lt_trans hw_rH hvw)), ite_eq_right (not_le.mpr hvw), hbal]
    · rw [duopoly_eq_rivalIdx hMn_m hk]

/-- Baseline `IsSR` for equal reserves `(SPA ρ, SPA ρ)` using `asymBaseVisit (max ρ M.a)`. -/
private lemma duopoly_base_isSR_eq (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    let Mn := M.br_atN n
    IsSR Mn (duopolySPAProfile Mn ρ ρ hρ0 hρ1.le hρ0 hρ1.le)
      (asymBaseVisit Mn (max ρ M.a)) := by
  intro Mn
  have hMn_m : Mn.m = 2 := hm
  have hMn_n : Mn.n = n := M.br_atN_n hn
  have hMn_F : Mn.F = M.F := rfl
  have hMn_Ah : br_Ah Mn = br_Ah M := rfl
  set w := max ρ M.a
  have hw0 : 0 ≤ w := le_trans hρ0 (le_max_left _ _)
  have hw1 : w ≤ 1 := max_le hρ1.le M.ha1.le
  have hprof : duopolySPAProfile Mn ρ ρ hρ0 hρ1.le hρ0 hρ1.le = fun _ => br_spa ρ := by
    funext j; unfold duopolySPAProfile; rw [br_spa_eq hρ0 hρ1.le]; split_ifs <;> rfl
  rw [hprof]
  have hsurp_eq : ∀ v ∈ Icc M.a 1,
      surplus Mn (br_spa ρ) (effDist Mn (asymBaseVisit Mn w) (seller0 Mn)) v =
      surplus Mn (br_spa ρ) (effDist Mn (asymBaseVisit Mn w) (rivalIdx Mn)) v := by
    intro v hv
    have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
    unfold surplus
    apply intervalIntegral_congr_Ioo hv0
    intro u hu
    rw [br_alloc_spa Mn hρ0 hρ1.le, br_alloc_spa Mn hρ0 hρ1.le]
    by_cases huρ : u < ρ
    · rw [ite_eq_left huρ, ite_eq_left huρ]
    · push Not at huρ
      rw [ite_eq_right (not_lt.mpr huρ), ite_eq_right (not_lt.mpr huρ)]
      have heff := br_effDist_asymBase Mn hMn_m hw0 hw1 hu.1.le (le_trans hu.2.le hv.2)
      rw [heff.1, heff.2 (rivalIdx Mn) (rivalIdx_ne_seller0 Mn), hMn_F, hMn_Ah]
      by_cases huw : u ≤ w
      · rw [ite_eq_left huw, ite_eq_left huw]
        by_cases hρa : M.a ≤ ρ
        · have hw_eq : w = ρ := max_eq_left hρa
          have hu_eq : u = w := le_antisymm huw (by linarith [hw_eq, huρ])
          rw [hu_eq]; unfold br_Ah; ring_nf
        · push Not at hρa
          have hw_eq : w = M.a := max_eq_right hρa.le
          have hua : u ≤ M.a := by rwa [← hw_eq]
          rw [hw_eq, M.hF_a, M.hF_below u hua]; unfold br_Ah; rw [M.hF_a]; ring_nf
      · rw [ite_eq_right huw, ite_eq_right huw]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k _
  by_cases hj : j = seller0 Mn <;> by_cases hk : k = seller0 Mn
  · subst hj; subst hk; exact le_rfl
  · subst hj; rw [duopoly_eq_rivalIdx hMn_m hk, hsurp_eq v hv]
  · subst hk; rw [duopoly_eq_rivalIdx hMn_m hj, hsurp_eq v hv]
  · rw [duopoly_eq_rivalIdx hMn_m hj, duopoly_eq_rivalIdx hMn_m hk]

/-- Positive seller-`H` revenue under equal reserves `ρ < 1` at `asymBaseVisit (max ρ M.a)`. -/
private lemma duopolyRH_expr_pos (M : Market) {n : ℕ} (hn : 2 ≤ n)
    {rH w : ℝ} (hrH0 : 0 ≤ rH) (hw_a : M.a ≤ w) (hw1 : w < 1) :
    0 < duopolyRH_expr M n rH w := by
  unfold duopolyRH_expr
  have hw0 : 0 ≤ w := le_trans M.ha0 hw_a
  have h1 : 0 ≤ (n : ℝ) * rH * ((1 - M.F w) / 2) * br_Ah M w ^ (n - 1) := by
    have hFw := (M.F_mem_Icc ⟨hw_a, hw1.le⟩).2
    have hApos := br_Ah_pos M hw0 hw1.le
    positivity
  have hcont : ContinuousOn (fun u => u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) (Icc w 1) :=
    (((continuousOn_id.mul (continuousOn_const.sub ((br_Ah_continuousOn M).mono (Icc_subset_Icc hw0 le_rfl)))).mul
      (((br_Ah_continuousOn M).mono (Icc_subset_Icc hw0 le_rfl)).pow (n - 2))).mul
      ((M.hf_cont.mono (Icc_subset_Icc hw_a le_rfl)).div_const 2))
  have hint_pos : 0 < ∫ u in w..1, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) := by
    apply intervalIntegral.integral_pos hw1 hcont
    · intro u hu
      have hu0 : 0 ≤ u := le_trans hw0 hu.1.le
      have hAb := br_Ah_bounds M hu0 hu.2
      have h1A : 0 ≤ 1 - br_Ah M u := by linarith [hAb.2]
      have hf := M.hf_pos u ⟨le_trans hw_a hu.1.le, hu.2⟩
      have hApos : 0 < br_Ah M u := by linarith [hAb.1]
      positivity
    · refine ⟨(w + 1) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      set m := (w + 1) / 2
      have hm_in : m ∈ Icc M.a 1 := ⟨by dsimp [m]; linarith [hw_a, hw1], by dsimp [m]; linarith [hw1]⟩
      have hm0 : 0 < m := lt_of_le_of_lt hw0 (by dsimp [m]; linarith)
      have hFm : M.F m < 1 := by
        rw [← M.hF_1]; exact M.F_strictMonoOn hm_in (right_mem_Icc.mpr M.ha1.le) (by dsimp [m]; linarith)
      have h1Am : 0 < 1 - br_Ah M m := by unfold br_Ah; linarith
      have hAm : 0 < br_Ah M m := br_Ah_pos M hm0.le hm_in.2
      have hfm : 0 < M.f m := M.hf_pos m hm_in
      positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  linarith [mul_pos (mul_pos hn_pos hn1_pos) hint_pos]

/-- Corner `w = 1` (`0 ≤ br_cutoffPhi M rL rH n 1`) ALWAYS fails equilibrium at every `n ≥ 2`:
seller `H` earns `0` at `asymBaseVisit 1` and strictly profits by cutting to `SPA r_L`. -/
private lemma duopoly_corner_w1_fails (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rL rH : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (hrH1 : rH ≤ 1)
    (hcorner : 0 ≤ br_cutoffPhi M rL rH n 1) :
    let Mn := M.br_atN n
    HasProfitableDeviation Mn (duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1) := by
  intro Mn
  have hMn_m : Mn.m = 2 := hm
  have hMn_n : Mn.n = n := M.br_atN_n hn
  have hMn_F : Mn.F = M.F := rfl
  have hMn_Ah : br_Ah Mn = br_Ah M := rfl
  have hMn_a : Mn.a = M.a := rfl
  have hrL1 : rL < 1 := lt_of_lt_of_le hrLH hrH1
  have hrH0 : 0 ≤ rH := by linarith
  -- 1. `asymBaseVisit Mn 1` is `IsSR` for `(SPA rL, SPA rH)`
  have hSR_base : IsSR Mn (duopolySPAProfile Mn rL rH hrL0 hrL1.le hrH0 hrH1) (asymBaseVisit Mn 1) := by
    have hprof : duopolySPAProfile Mn rL rH hrL0 hrL1.le hrH0 hrH1 =
        (fun j => if j = seller0 Mn then br_spa rL else br_spa rH) := by
      funext j; unfold duopolySPAProfile; split_ifs
      · exact (br_spa_eq hrL0 hrL1.le).symm
      · exact (br_spa_eq hrH0 hrH1).symm
    rw [hprof]
    have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
    have hFn1 : ContinuousOn (fun u => M.F u ^ (n - 1)) (Icc 0 1) := hFc.pow (n - 1)
    have hphi1 : (1 - rH) ≤ ∫ u in rL..1, M.F u ^ (n - 1) := by
      unfold br_cutoffPhi br_Ah at hcorner
      rw [M.hF_1] at hcorner
      have hrew : (fun u => ((1 - (1 : ℝ)) / 2 + M.F u) ^ (n - 1)) = (fun u => M.F u ^ (n - 1)) := by
        ext u; ring_nf
      rw [hrew] at hcorner
      have h1 : ((1 + (1 : ℝ)) / 2) ^ (n - 1) = 1 := by norm_num
      rw [h1, mul_one] at hcorner; linarith
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
    have hv0 : 0 ≤ v := le_trans M.ha0 hv.1
    have hθ_H : (asymBaseVisit Mn 1).θ (rivalIdx Mn) v = 0 := by
      unfold asymBaseVisit; rw [br_visit_rival Mn hMn_m _ _ _ _ (rivalIdx_ne_seller0 Mn), ite_eq_left hv.2]; ring
    by_cases hj : j = seller0 Mn
    · subst hj
      by_cases hk : k = seller0 Mn
      · subst hk; exact le_rfl
      · rw [duopoly_eq_rivalIdx hMn_m hk]; simp only [rivalIdx_ne_seller0 Mn, ↓reduceIte]
        have hs0 : surplus Mn (br_spa rL) (effDist Mn (asymBaseVisit Mn 1) (seller0 Mn)) v =
            if v ≤ rL then 0 else ∫ u in rL..v, M.F u ^ (n - 1) := by
          set G0 := effDist Mn (asymBaseVisit Mn 1) (seller0 Mn)
          have h0_rL : IntervalIntegrable (alloc Mn (br_spa rL) G0) volume 0 rL ∧
              surplus Mn (br_spa rL) G0 rL = 0 := by
            have h := br_surplus_step Mn (br_spa rL) G0 hrL0 (br_surplus_zero _ _ _).1
              (φ := fun _ => 0) continuousOn_const
              (fun u hu => by rw [br_alloc_spa Mn hrL0 hrL1.le]; simp [hu.2])
            rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h
          split_ifs with h1
          · have h := br_surplus_step Mn (br_spa rL) G0 hv0 (br_surplus_zero _ _ _).1
              (φ := fun _ => 0) continuousOn_const
              (fun u hu => by rw [br_alloc_spa Mn hrL0 hrL1.le]; simp [lt_of_lt_of_le hu.2 h1])
            rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h.2
          · push Not at h1
            have h := br_surplus_step Mn (br_spa rL) G0 h1.le h0_rL.1 (hFn1.mono (Icc_subset_Icc hrL0 hv.2))
              (fun u hu => by
                rw [br_alloc_spa Mn hrL0 hrL1.le, ite_eq_right (not_lt.mpr hu.1.le)]
                dsimp [G0]
                rw [(br_effDist_asymBase Mn hMn_m zero_le_one le_rfl (le_trans hrL0 hu.1.le) (le_trans hu.2.le hv.2)).1,
                  ite_eq_left (le_trans hu.2.le hv.2), hMn_n, hMn_F, M.hF_1]; ring_nf)
            rw [h0_rL.2, zero_add] at h; exact h.2
        have hsH : surplus Mn (br_spa rH) (effDist Mn (asymBaseVisit Mn 1) (rivalIdx Mn)) v =
            if v ≤ rH then 0 else v - rH := by
          set GH := effDist Mn (asymBaseVisit Mn 1) (rivalIdx Mn)
          have h0_rH : IntervalIntegrable (alloc Mn (br_spa rH) GH) volume 0 rH ∧
              surplus Mn (br_spa rH) GH rH = 0 := by
            have h := br_surplus_step Mn (br_spa rH) GH hrH0 (br_surplus_zero _ _ _).1
              (φ := fun _ => 0) continuousOn_const
              (fun u hu => by rw [br_alloc_spa Mn hrH0 hrH1]; simp [hu.2])
            rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h
          split_ifs with h1
          · have h := br_surplus_step Mn (br_spa rH) GH hv0 (br_surplus_zero _ _ _).1
              (φ := fun _ => 0) continuousOn_const
              (fun u hu => by rw [br_alloc_spa Mn hrH0 hrH1]; simp [lt_of_lt_of_le hu.2 h1])
            rw [(br_surplus_zero _ _ _).2, intervalIntegral.integral_zero, add_zero] at h; exact h.2
          · push Not at h1
            have h := br_surplus_step Mn (br_spa rH) GH h1.le h0_rH.1 (φ := fun _ => 1) continuousOn_const
              (fun u hu => by
                rw [br_alloc_spa Mn hrH0 hrH1, ite_eq_right (not_lt.mpr hu.1.le)]
                dsimp [GH]
                rw [(br_effDist_asymBase Mn hMn_m zero_le_one le_rfl (le_trans hrH0 hu.1.le) (le_trans hu.2.le hv.2)).2 _ (rivalIdx_ne_seller0 Mn),
                  ite_eq_left (le_trans hu.2.le hv.2), hMn_n, hMn_Ah]
                unfold br_Ah; rw [M.hF_1]; norm_num)
            rw [h0_rH.2, zero_add, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h; exact h.2
        rw [hs0, hsH]
        by_cases hvL : v ≤ rL
        · rw [ite_eq_left hvL, ite_eq_left (le_trans hvL hrLH.le)]
        · push Not at hvL
          rw [ite_eq_right (not_le.mpr hvL)]
          by_cases hvH : v ≤ rH
          · rw [ite_eq_left hvH]
            exact intervalIntegral.integral_nonneg hvL.le
              (fun u hu => pow_nonneg (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hu.1, le_trans hu.2 hv.2⟩).1 _)
          · push Not at hvH
            rw [ite_eq_right (not_le.mpr hvH)]
            have hi1 : IntervalIntegrable (fun u => M.F u ^ (n - 1)) volume rL v :=
              (hFn1.mono (by rw [uIcc_of_le hvL.le]; exact Icc_subset_Icc hrL0 hv.2)).intervalIntegrable
            have hi2 : IntervalIntegrable (fun u => M.F u ^ (n - 1)) volume v 1 :=
              (hFn1.mono (by rw [uIcc_of_le hv.2]; exact Icc_subset_Icc hv0 le_rfl)).intervalIntegrable
            have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
            have hle : ∫ u in v..1, M.F u ^ (n - 1) ≤ 1 - v := by
              have hc : ∫ _ in v..1, (1 : ℝ) ∂volume = 1 - v := by
                rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
              rw [← hc]
              exact intervalIntegral.integral_mono_on hv.2 hi2 intervalIntegrable_const
                (fun u hu => pow_le_one₀ (br_F_mem_Icc_zero_one M ⟨le_trans hv0 hu.1, hu.2⟩).1
                  (br_F_mem_Icc_zero_one M ⟨le_trans hv0 hu.1, hu.2⟩).2)
            linarith [hsp, hphi1, hle]
    · rw [duopoly_eq_rivalIdx hMn_m hj] at hjpos; linarith
  -- 2. Seller H earns 0 at `asymBaseVisit Mn 1`
  have hrev_base : sellerRev Mn (SPA rH hrH0 hrH1) (asymBaseVisit Mn 1) (rivalIdx Mn) = 0 := by
    unfold sellerRev
    have h0 : ∫ v in Mn.a..1,
        payment Mn (SPA rH hrH0 hrH1) (effDist Mn (asymBaseVisit Mn 1) (rivalIdx Mn)) v *
          (asymBaseVisit Mn 1).θ (rivalIdx Mn) v * Mn.f v = 0 := by
      rw [hMn_a, intervalIntegral_congr_Ioo M.ha1.le (g := fun _ => 0) (fun v hv => by
        have hθ : (asymBaseVisit Mn 1).θ (rivalIdx Mn) v = 0 := by
          unfold asymBaseVisit; rw [br_visit_rival Mn hMn_m _ _ _ _ (rivalIdx_ne_seller0 Mn), ite_eq_left hv.2.le]; ring
        rw [hθ]; ring), intervalIntegral.integral_zero]
    rw [h0, mul_zero]
  -- 3. Seller H deviates to `SPA rL` and earns strictly positive revenue!
  have hprof_dev : (fun j => if j = rivalIdx Mn then SPA rL hrL0 hrL1.le
      else duopolySPAProfile Mn rL rH hrL0 hrL1.le hrH0 hrH1 j) =
      duopolySPAProfile Mn rL rL hrL0 hrL1.le hrL0 hrL1.le := by
    funext j; unfold duopolySPAProfile
    by_cases hj : j = seller0 Mn
    · subst hj
      rw [ite_eq_right (Ne.symm (rivalIdx_ne_seller0 Mn)), ite_eq_left rfl, ite_eq_left rfl]
    · rw [duopoly_eq_rivalIdx hMn_m hj, ite_eq_left rfl, ite_eq_right (rivalIdx_ne_seller0 Mn)]
  have hSR_dev : IsSR Mn (fun j => if j = rivalIdx Mn then SPA rL hrL0 hrL1.le
      else duopolySPAProfile Mn rL rH hrL0 hrL1.le hrH0 hrH1 j) (asymBaseVisit Mn (max rL M.a)) := by
    rw [hprof_dev]; exact duopoly_base_isSR_eq M hm hn hrL0 hrL1
  have hrev_dev : 0 < sellerRev Mn (SPA rL hrL0 hrL1.le) (asymBaseVisit Mn (max rL M.a)) (rivalIdx Mn) := by
    rw [← br_spa_eq hrL0 hrL1.le,
      duopolyRH_exact M hm hn hrL0 hrL1 (le_max_left _ _) (le_max_right _ _) (max_le hrL1.le M.ha1.le)]
    exact duopolyRH_expr_pos M hn hrL0 (le_max_right _ _) (max_lt hrL1 M.ha1)
  refine ⟨rivalIdx Mn, SPA rL hrL0 hrL1.le, asymBaseVisit Mn 1, asymBaseVisit Mn (max rL M.a),
    hSR_base, hSR_dev, ?_⟩
  have hAt : duopolySPAProfile Mn rL rH hrL0 hrL1.le hrH0 hrH1 (rivalIdx Mn) = SPA rH hrH0 hrH1 := by
    unfold duopolySPAProfile; rw [ite_eq_right (rivalIdx_ne_seller0 Mn)]
  rw [hAt, hrev_base]; exact hrev_dev

/-- Binomial derivative helper: `d/dw [∫_{rL}^w ((1 - M.F w)/2 + M.F v)^(n-1) dv] = A(w)^(n-1) - (f(w)/2)*(n-1)*∫_{rL}^w F_L^(n-2)`. -/
private lemma duopolyFL_int_hasDerivAt (M : Market) {n : ℕ} (hn : 2 ≤ n)
    {rL w : ℝ} (hrL0 : 0 ≤ rL) (hw_rL : rL < w) (hw : w ∈ Ioo M.a 1) :
    HasDerivAt (fun t => ∫ v in rL..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1))
      (br_Ah M w ^ (n - 1) - (M.f w / 2) * ((n : ℝ) - 1) *
        ∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2)) w := by
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hw0 : 0 < w := lt_of_le_of_lt M.ha0 hw.1
  have hq_d : HasDerivAt (fun t => (1 - M.F t) / 2) (-(M.f w / 2)) w := by
    have h := ((M.hF_deriv_open w hw).const_sub (1 : ℝ)).div_const 2
    convert h using 1; ring
  have hterm_d : ∀ k ∈ Finset.range n,
      HasDerivAt (fun t => (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) *
          ∫ v in rL..t, M.F v ^ (n - 1 - k))
        (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2))) *
          (∫ v in rL..w, M.F v ^ (n - 1 - k)) +
         (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F w ^ (n - 1 - k)) w := by
    intro k _
    have h1 : HasDerivAt (fun t => ((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k)
        (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2)))) w :=
      (hq_d.pow k).const_mul _
    have h2 : HasDerivAt (fun t => ∫ v in rL..t, M.F v ^ (n - 1 - k)) (M.F w ^ (n - 1 - k)) w := by
      have hFk : ContinuousOn (fun v => M.F v ^ (n - 1 - k)) (Icc 0 1) := hFc.pow _
      apply intervalIntegral.integral_hasDerivAt_right
      · exact (hFk.mono (by rw [uIcc_of_le hw_rL.le]; exact Icc_subset_Icc hrL0 hw.2.le)).intervalIntegrable
      · exact (hFk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w ⟨hw0, hw.2⟩
      · exact hFk.continuousAt (Icc_mem_nhds hw0 hw.2)
    exact h1.fun_mul h2
  have hsum_d := HasDerivAt.fun_sum hterm_d
  -- Equality of functions on a neighborhood `Ioo (max rL M.a) 1` of `w`
  have heq_nhds : (fun t => ∫ v in rL..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1)) =ᶠ[𝓝 w]
      (fun t => ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) *
        ∫ v in rL..t, M.F v ^ (n - 1 - k)) := by
    filter_upwards [Ioo_mem_nhds (max_lt hw_rL hw.1) hw.2] with t ht
    have hrt : rL ≤ t := (le_of_lt (lt_of_le_of_lt (le_max_left _ _) ht.1))
    have hbin : ∀ v, ((1 - M.F t) / 2 + M.F v) ^ (n - 1) =
        ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) * M.F v ^ (n - 1 - k) := by
      intro v; rw [add_pow, show n - 1 + 1 = n by omega]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    simp_rw [hbin]
    rw [intervalIntegral_finset_sum_local (Finset.range n)
      (f := fun k v => (((n - 1).choose k : ℝ) * ((1 - M.F t) / 2) ^ k) * M.F v ^ (n - 1 - k))
      (fun k _ => (((hFc.pow (n - 1 - k)).mono
        (by rw [uIcc_of_le hrt]; exact Icc_subset_Icc hrL0 ht.2.le)).intervalIntegrable).const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [intervalIntegral.integral_const_mul]
  -- Simplify the derivative sum into `A(w)^(n-1) - (f(w)/2)*(n-1)*∫ F_L^(n-2)`
  have hval : ∑ k ∈ Finset.range n,
      (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2))) *
          (∫ v in rL..w, M.F v ^ (n - 1 - k)) +
       (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F w ^ (n - 1 - k)) =
      br_Ah M w ^ (n - 1) - (M.f w / 2) * ((n : ℝ) - 1) *
        ∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) := by
    rw [Finset.sum_add_distrib]
    have hpart2 : ∑ k ∈ Finset.range n, (((n - 1).choose k : ℝ) * ((1 - M.F w) / 2) ^ k) * M.F w ^ (n - 1 - k) =
        br_Ah M w ^ (n - 1) := by
      have hA : br_Ah M w = (1 - M.F w) / 2 + M.F w := by unfold br_Ah; ring
      rw [hA, add_pow, show n - 1 + 1 = n by omega]
      refine Finset.sum_congr rfl fun k _ => ?_; ring
    have hpart1 : ∑ k ∈ Finset.range n,
        (((n - 1).choose k : ℝ) * ((k : ℝ) * ((1 - M.F w) / 2) ^ (k - 1) * (-(M.f w / 2))) *
          (∫ v in rL..w, M.F v ^ (n - 1 - k))) =
        -(M.f w / 2) * ((n : ℝ) - 1) * ∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) := by
      have hbin2 : ∀ v, ((1 - M.F w) / 2 + M.F v) ^ (n - 2) =
          ∑ j ∈ Finset.range (n - 1),
            (((n - 2).choose j : ℝ) * ((1 - M.F w) / 2) ^ j) * M.F v ^ (n - 2 - j) := by
        intro v; rw [add_pow, show n - 2 + 1 = n - 1 by omega]
        refine Finset.sum_congr rfl fun j _ => ?_; ring
      simp_rw [hbin2]
      rw [intervalIntegral_finset_sum_local (Finset.range (n - 1))
        (f := fun j v => (((n - 2).choose j : ℝ) * ((1 - M.F w) / 2) ^ j) * M.F v ^ (n - 2 - j))
        (fun j _ => (((hFc.pow (n - 2 - j)).mono
          (by rw [uIcc_of_le hw_rL.le]; exact Icc_subset_Icc hrL0 hw.2.le)).intervalIntegrable).const_mul _)]
      simp_rw [intervalIntegral.integral_const_mul]
      have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by congr 1; omega
      rw [Finset.mul_sum, hrange, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hchoose_nat : ∀ m k, (m + 1) * m.choose k = (m + 1).choose (k + 1) * (k + 1) := by
        intro m; induction m with
        | zero =>
          intro k; cases k with
          | zero => simp
          | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
        | succ m ih =>
          intro k; cases k with
          | zero => simp
          | succ k =>
            have h1 := ih k
            have h2 := ih (k + 1)
            have h3 : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) := Nat.choose_succ_succ m k
            rw [Nat.choose_succ_succ (m + 1) (k + 1), Nat.choose_succ_succ m k]
            simp only [Nat.succ_eq_add_one] at h1 h2 h3 ⊢
            nlinarith
      refine Finset.sum_congr rfl fun j hj => ?_
      have hch : ((n - 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((n : ℝ) - 1) * ((n - 2).choose j : ℝ) := by
        have hn1 : n - 1 = (n - 2) + 1 := by omega
        have hc := hchoose_nat (n - 2) j
        rw [← hn1] at hc
        have hR : ((n - 1 : ℕ) : ℝ) * ((n - 2).choose j : ℝ) =
            ((n - 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          have := congrArg (Nat.cast (R := ℝ)) hc; push_cast at this ⊢; linarith
        have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hn1c] at hR; linarith
      have hsub : n - 1 - (j + 1) = n - 2 - j := by omega
      have hj1 : j + 1 - 1 = j := by omega
      rw [hsub, hj1]
      calc ((n - 1).choose (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * ((1 - M.F w) / 2) ^ j * -(M.f w / 2)) *
            ∫ v in rL..w, M.F v ^ (n - 2 - j)
          = (((n - 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) *
            (((1 - M.F w) / 2) ^ j * -(M.f w / 2) * ∫ v in rL..w, M.F v ^ (n - 2 - j)) := by ring
        _ = (((n : ℝ) - 1) * ((n - 2).choose j : ℝ)) *
            (((1 - M.F w) / 2) ^ j * -(M.f w / 2) * ∫ v in rL..w, M.F v ^ (n - 2 - j)) := by rw [hch]
        _ = -(M.f w / 2) * ((n : ℝ) - 1) *
            (((n - 2).choose j : ℝ) * ((1 - M.F w) / 2) ^ j * ∫ v in rL..w, M.F v ^ (n - 2 - j)) := by ring
    rw [hpart1, hpart2]; ring
  rw [hval] at hsum_d
  exact hsum_d.congr_of_eventuallyEq heq_nhds

/-- Exact derivative of `w ↦ duopolyRofW M rL n w`:
`r'(w) = (f(w) / (2 * A(w))) * (I_n(r(w), w) + J_n(w)) > 0`. -/
private lemma duopolyRofW_hasDerivAt (M : Market) {n : ℕ} (hn : 2 ≤ n)
    {rL w : ℝ} (hrL0 : 0 ≤ rL) (hw_rL : rL < w) (hw : w ∈ Ioo M.a 1) :
    HasDerivAt (duopolyRofW M rL n)
      ((M.f w / (2 * br_Ah M w)) * (duopolyIn n (duopolyRofW M rL n w) w + duopolyJn M rL n w)) w := by
  have hw0 : 0 < w := lt_of_le_of_lt M.ha0 hw.1
  have hApos : 0 < br_Ah M w := br_Ah_pos M hw0.le hw.2.le
  have hAn1_ne : br_Ah M w ^ (n - 1) ≠ 0 := (pow_pos hApos _).ne'
  have hP := duopolyFL_int_hasDerivAt M hn hrL0 hw_rL hw
  have hA_d := br_Ah_hasDerivAt M hw
  have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hn2c : n - 1 - 1 = n - 2 := by omega
  have hAn1_d : HasDerivAt (fun t => br_Ah M t ^ (n - 1))
      (((n : ℝ) - 1) * br_Ah M w ^ (n - 2) * (M.f w / 2)) w := by
    have h := hA_d.pow (n - 1); rw [hn1c, hn2c] at h; exact h
  have hq := (hasDerivAt_id w).fun_sub (hP.fun_div hAn1_d hAn1_ne)
  have hfn : duopolyRofW M rL n =
      fun t => id t - (∫ v in rL..t, ((1 - M.F t) / 2 + M.F v) ^ (n - 1)) / br_Ah M t ^ (n - 1) := rfl
  rw [hfn]
  refine hq.congr_deriv ?_
  unfold duopolyIn duopolyJn
  dsimp only [id]
  set A := br_Ah M w
  set P := ∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1)
  set Q := ∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 2)
  have hJn_eq : ∫ v in rL..w, (((1 - M.F w) / 2 + M.F v) / A) ^ (n - 2) = Q / A ^ (n - 2) := by
    simp_rw [div_pow]; rw [intervalIntegral.integral_div]
  have hApow : A ^ (n - 2) * A = A ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  rw [hJn_eq]
  have hAn2_ne : A ^ (n - 2) ≠ 0 := (pow_pos hApos _).ne'
  field_simp [hApos.ne', hAn1_ne, hAn2_ne]
  rw [← hApow]; ring

/-- Positivity of `I_n(r(w), w) + J_n(w)` (hence `r'(w) > 0`) for every `w ∈ Ioo (max rL M.a) 1`. -/
private lemma duopolyRofW_deriv_pos (M : Market) {n : ℕ} (hn : 2 ≤ n)
    {rL w : ℝ} (hrL0 : 0 ≤ rL) (hw_rL : rL < w) (hw : w ∈ Ioo M.a 1) :
    0 < duopolyIn n (duopolyRofW M rL n w) w + duopolyJn M rL n w ∧
    0 < (M.f w / (2 * br_Ah M w)) * (duopolyIn n (duopolyRofW M rL n w) w + duopolyJn M rL n w) := by
  have hw0 : 0 < w := lt_of_le_of_lt M.ha0 hw.1
  have hApos : 0 < br_Ah M w := br_Ah_pos M hw0.le hw.2.le
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hFw1 : M.F w < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn (Ioo_subset_Icc_self hw) (right_mem_Icc.mpr M.ha1.le) hw.2
  have hFL_pos : ∀ v ∈ Icc rL w, 0 < (1 - M.F w) / 2 + M.F v := fun v hv => by
    have := (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1, le_trans hv.2 hw.2.le⟩).1
    linarith
  have hP_pos : 0 < ∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1) := by
    apply intervalIntegral.integral_pos hw_rL
      ((continuousOn_const.add (hFc.mono (Icc_subset_Icc hrL0 hw.2.le))).pow (n - 1))
      (fun v hv => pow_nonneg (hFL_pos v ⟨hv.1.le, hv.2⟩).le _)
    refine ⟨(rL + w) / 2, ⟨by linarith, by linarith⟩,
      pow_pos (hFL_pos _ ⟨by linarith, by linarith⟩) _⟩
  have hJn_nn : 0 ≤ duopolyJn M rL n w := by
    unfold duopolyJn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine mul_nonneg (by linarith) (intervalIntegral.integral_nonneg hw_rL.le fun v hv => ?_)
    exact pow_nonneg (div_nonneg (hFL_pos v hv).le hApos.le) _
  have hIn_pos : 0 < duopolyIn n (duopolyRofW M rL n w) w := by
    unfold duopolyIn duopolyRofW
    rw [sub_sub_cancel]
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact mul_pos (by linarith) (div_pos hP_pos (pow_pos hApos _))
  have hsum : 0 < duopolyIn n (duopolyRofW M rL n w) w + duopolyJn M rL n w := by linarith
  have hfw : 0 < M.f w := M.hf_pos w (Ioo_subset_Icc_self hw)
  exact ⟨hsum, mul_pos (by positivity) hsum⟩

/-- Exact `w`-derivative of `w ↦ duopolyRH_expr M n (duopolyRofW M rL n w) w`:
`dR_H/dw = n * (f(w) / 2) * A(w)^(n-2) * (q_w * J_n - r(w) * A(w))`. -/
private lemma duopolyRHofW_hasDerivAt (M : Market) {n : ℕ} (hn : 2 ≤ n)
    {rL w : ℝ} (hrL0 : 0 ≤ rL) (hw_rL : rL < w) (hw : w ∈ Ioo M.a 1) :
    HasDerivAt (fun t => duopolyRH_expr M n (duopolyRofW M rL n t) t)
      ((n : ℝ) * (M.f w / 2) * br_Ah M w ^ (n - 2) *
        (((1 - M.F w) / 2) * duopolyJn M rL n w - duopolyRofW M rL n w * br_Ah M w)) w := by
  have hw0 : 0 < w := lt_of_le_of_lt M.ha0 hw.1
  have hApos : 0 < br_Ah M w := br_Ah_pos M hw0.le hw.2.le
  have hr_d := duopolyRofW_hasDerivAt M hn hrL0 hw_rL hw
  have hA_d := br_Ah_hasDerivAt M hw
  have hq_d : HasDerivAt (fun t => (1 - M.F t) / 2) (-(M.f w / 2)) w := by
    have h := ((M.hF_deriv_open w hw).const_sub (1 : ℝ)).div_const 2
    convert h using 1; ring
  have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hn2c : n - 1 - 1 = n - 2 := by omega
  have hAn1_d : HasDerivAt (fun t => br_Ah M t ^ (n - 1))
      (((n : ℝ) - 1) * br_Ah M w ^ (n - 2) * (M.f w / 2)) w := by
    have h := hA_d.pow (n - 1); rw [hn1c, hn2c] at h; exact h
  have hterm1 : HasDerivAt (fun t => (n : ℝ) * duopolyRofW M rL n t * ((1 - M.F t) / 2) * br_Ah M t ^ (n - 1))
      (((n : ℝ) * ((M.f w / (2 * br_Ah M w)) * (duopolyIn n (duopolyRofW M rL n w) w + duopolyJn M rL n w)) *
          ((1 - M.F w) / 2) +
        (n : ℝ) * duopolyRofW M rL n w * (-(M.f w / 2))) * br_Ah M w ^ (n - 1) +
       ((n : ℝ) * duopolyRofW M rL n w * ((1 - M.F w) / 2)) *
          (((n : ℝ) - 1) * br_Ah M w ^ (n - 2) * (M.f w / 2))) w :=
    (((hr_d.const_mul (n : ℝ)).fun_mul hq_d).fun_mul hAn1_d)
  have htail_cont : ContinuousOn (fun u => u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) (Icc M.a 1) :=
    (((continuousOn_id.mul (continuousOn_const.sub ((br_Ah_continuousOn M).mono (Icc_subset_Icc M.ha0 le_rfl)))).mul
      (((br_Ah_continuousOn M).mono (Icc_subset_Icc M.ha0 le_rfl)).pow (n - 2))).mul
      (M.hf_cont.div_const 2))
  have htail_d : HasDerivAt (fun t => ∫ u in t..1, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2))
      (-(w * (1 - br_Ah M w) * br_Ah M w ^ (n - 2) * (M.f w / 2))) w := by
    apply intervalIntegral.integral_hasDerivAt_left
    · exact (htail_cont.mono (by rw [uIcc_of_le hw.2.le]; exact Icc_subset_Icc hw.1.le le_rfl)).intervalIntegrable
    · exact (htail_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo w hw
    · exact htail_cont.continuousAt (Icc_mem_nhds hw.1 hw.2)
  have htot := hterm1.fun_add (htail_d.const_mul ((n : ℝ) * ((n : ℝ) - 1)))
  have hfn : (fun t => duopolyRH_expr M n (duopolyRofW M rL n t) t) =
      fun t => (n : ℝ) * duopolyRofW M rL n t * ((1 - M.F t) / 2) * br_Ah M t ^ (n - 1) +
        (n : ℝ) * ((n : ℝ) - 1) * ∫ u in t..1, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) := rfl
  rw [hfn]
  refine htot.congr_deriv ?_
  unfold duopolyIn
  have h1Aw : 1 - br_Ah M w = (1 - M.F w) / 2 := by unfold br_Ah; ring
  have hApow : br_Ah M w ^ (n - 2) * br_Ah M w = br_Ah M w ^ (n - 1) := by
    rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
  rw [h1Aw, ← hApow]
  field_simp [hApos.ne']
  ring

/-- Local inverse properties of `duopolyWofR M rL n` near an interior cutoff `w ∈ (max rH M.a, 1)`. -/
private lemma duopolyWofR_local_inv (M : Market) {n : ℕ} (hn : 2 ≤ n)
    {rL rH w : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (hrH1 : rH < 1)
    (hw_rH : rH < w) (hw_a : M.a < w) (hw1 : w < 1) (hphi : br_cutoffPhi M rL rH n w = 0) :
    duopolyWofR M rL n rH = w ∧
    ContinuousAt (duopolyWofR M rL n) rH ∧
    (∀ᶠ r in 𝓝 rH, r ∈ Ioo rL 1 ∧ duopolyWofR M rL n r ∈ Ioo (max r M.a) 1 ∧
      br_cutoffPhi M rL r n (duopolyWofR M rL n r) = 0 ∧
      duopolyRofW M rL n (duopolyWofR M rL n r) = r) := by
  have hw_rL : rL < w := lt_trans hrLH hw_rH
  have hphi_iff : ∀ r w', w' ∈ Ioo (max rL M.a) 1 →
      (br_cutoffPhi M rL r n w' = 0 ↔ duopolyRofW M rL n w' = r) := by
    intro r w' hw'
    have hApos : 0 < br_Ah M w' ^ (n - 1) :=
      pow_pos (br_Ah_pos M (le_trans M.ha0 (lt_of_le_of_lt (le_max_right _ _) hw'.1).le) hw'.2.le) _
    unfold br_cutoffPhi duopolyRofW
    constructor
    · intro h; have h1 : ∫ v in rL..w', ((1 - M.F w') / 2 + M.F v) ^ (n - 1) = (w' - r) * br_Ah M w' ^ (n - 1) := by linarith
      rw [h1, mul_div_cancel_right₀ _ hApos.ne']; ring
    · intro h
      have h1 : (∫ v in rL..w', ((1 - M.F w') / 2 + M.F v) ^ (n - 1)) / br_Ah M w' ^ (n - 1) = w' - r := by linarith
      have h2 := (div_eq_iff hApos.ne').mp h1
      linarith
  have hR_mono : StrictMonoOn (duopolyRofW M rL n) (Ioo (max rL M.a) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro x hx
      exact (duopolyRofW_hasDerivAt M hn hrL0 (lt_of_le_of_lt (le_max_left _ _) hx.1)
        ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      have hd := duopolyRofW_hasDerivAt M hn hrL0 (lt_of_le_of_lt (le_max_left _ _) hx.1)
        ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩
      rw [hd.deriv]
      exact (duopolyRofW_deriv_pos M hn hrL0 (lt_of_le_of_lt (le_max_left _ _) hx.1)
        ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩).2
  have hR_cont : ContinuousOn (duopolyRofW M rL n) (Ioo (max rL M.a) 1) := fun x hx =>
    (duopolyRofW_hasDerivAt M hn hrL0 (lt_of_le_of_lt (le_max_left _ _) hx.1)
      ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩).continuousAt.continuousWithinAt
  have hR_lt_id : ∀ x ∈ Ioo (max rL M.a) 1, duopolyRofW M rL n x < x := by
    intro x hx
    have hpos := (duopolyRofW_deriv_pos M hn hrL0 (lt_of_le_of_lt (le_max_left _ _) hx.1)
      ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩).1
    have hx_in : x ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt (le_max_right _ _) hx.1, hx.2⟩
    have hFw1 : M.F x < 1 := by
      rw [← M.hF_1]; exact M.F_strictMonoOn (Ioo_subset_Icc_self hx_in) (right_mem_Icc.mpr M.ha1.le) hx.2
    have hFL_pos : ∀ v ∈ Icc rL x, 0 < (1 - M.F x) / 2 + M.F v := fun v hv => by
      linarith [(br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1, le_trans hv.2 hx.2.le⟩).1, hFw1]
    have hx_rL : rL < x := lt_of_le_of_lt (le_max_left _ _) hx.1
    have hP_pos : 0 < ∫ v in rL..x, ((1 - M.F x) / 2 + M.F v) ^ (n - 1) :=
      intervalIntegral.integral_pos hx_rL
        ((continuousOn_const.add ((br_F_continuousOn_zero_one M).mono (Icc_subset_Icc hrL0 hx.2.le))).pow _)
        (fun v hv => pow_nonneg (hFL_pos v ⟨hv.1.le, hv.2⟩).le _)
        ⟨(rL + x) / 2, ⟨by linarith, by linarith⟩, pow_pos (hFL_pos _ ⟨by linarith, by linarith⟩) _⟩
    have hApos := br_Ah_pos M (le_trans M.ha0 hx_in.1.le) hx.2.le
    unfold duopolyRofW; linarith [div_pos hP_pos (pow_pos hApos (n - 1))]
  have hRw : duopolyRofW M rL n w = rH := (hphi_iff rH w ⟨max_lt hw_rL hw_a, hw1⟩).mp hphi
  -- Unique characterization of `duopolyWofR` whenever a root exists with `rL < r`
  have hW_eq_of_root : ∀ r w', rL < r → w' ∈ Ioo (max rL M.a) 1 → duopolyRofW M rL n w' = r →
      duopolyWofR M rL n r = w' := by
    intro r w' hr_gt hw' hRw'
    have hwr : r < w' := by rw [← hRw']; exact hR_lt_id w' hw'
    have hwa' : M.a < w' := lt_of_le_of_lt (le_max_right _ _) hw'.1
    have hex : ∃ z ∈ Ioo (max r M.a) 1, br_cutoffPhi M rL r n z = 0 :=
      ⟨w', ⟨max_lt hwr hwa', hw'.2⟩, (hphi_iff r w' hw').mpr hRw'⟩
    have hdef : duopolyWofR M rL n r = hex.choose := by unfold duopolyWofR; exact dite_eq_left hex
    rw [hdef]
    have hch := hex.choose_spec
    have hch_rL : rL < hex.choose := lt_trans hr_gt (lt_of_le_of_lt (le_max_left _ _) hch.1.1)
    have hch_in : hex.choose ∈ Ioo (max rL M.a) 1 := ⟨max_lt hch_rL (lt_of_le_of_lt (le_max_right _ _) hch.1.1), hch.1.2⟩
    exact hR_mono.injOn hch_in hw' (((hphi_iff r hex.choose hch_in).mp hch.2).trans hRw'.symm)
  have hW_rH : duopolyWofR M rL n rH = w := hW_eq_of_root rH w hrLH ⟨max_lt hw_rL hw_a, hw1⟩ hRw
  -- Local image contains a neighborhood of `rH` for any small `η > 0`
  have hloc : ∀ η > 0, ∃ δ > 0, ∀ r, |r - rH| < δ →
      ∃ w' ∈ Ioo (max rL M.a) 1, |w' - w| < η ∧ duopolyRofW M rL n w' = r := by
    intro η hη
    let ε := min (η / 2) (min ((w - max rL M.a) / 2) ((1 - w) / 2))
    have hε : 0 < ε := lt_min (by positivity) (lt_min (by have := max_lt hw_rL hw_a; linarith) (by linarith))
    have hε1 : ε ≤ η / 2 := min_le_left _ _
    have hε2 : ε ≤ (w - max rL M.a) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε3 : ε ≤ (1 - w) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsub : Icc (w - ε) (w + ε) ⊆ Ioo (max rL M.a) 1 := fun x hx =>
      ⟨by linarith [hx.1, hε2], by linarith [hx.2, hε3]⟩
    have hr_lo : duopolyRofW M rL n (w - ε) < rH := by
      rw [← hRw]; exact hR_mono (hsub (left_mem_Icc.mpr (by linarith))) ⟨max_lt hw_rL hw_a, hw1⟩ (by linarith)
    have hr_hi : rH < duopolyRofW M rL n (w + ε) := by
      rw [← hRw]; exact hR_mono ⟨max_lt hw_rL hw_a, hw1⟩ (hsub (right_mem_Icc.mpr (by linarith))) (by linarith)
    refine ⟨min (rH - duopolyRofW M rL n (w - ε)) (duopolyRofW M rL n (w + ε) - rH),
      lt_min (by linarith) (by linarith), fun r hr => ?_⟩
    have hr_in : r ∈ Icc (duopolyRofW M rL n (w - ε)) (duopolyRofW M rL n (w + ε)) := by
      have h1 : |r - rH| < rH - duopolyRofW M rL n (w - ε) := lt_of_lt_of_le hr (min_le_left _ _)
      have h2 : |r - rH| < duopolyRofW M rL n (w + ε) - rH := lt_of_lt_of_le hr (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2).2]⟩
    obtain ⟨w', hw'_cc, hRw'⟩ := intermediate_value_Icc (by linarith : w - ε ≤ w + ε) (hR_cont.mono hsub) hr_in
    exact ⟨w', hsub hw'_cc, by rw [abs_lt]; constructor <;> linarith [hw'_cc.1, hw'_cc.2, hε1], hRw'⟩
  have hW_cont : ContinuousAt (duopolyWofR M rL n) rH := by
    rw [Metric.continuousAt_iff]; intro η hη
    obtain ⟨δ, hδ, hmap⟩ := hloc η hη
    refine ⟨min δ (rH - rL), lt_min hδ (sub_pos.mpr hrLH), fun r hr => ?_⟩
    rw [Real.dist_eq] at hr ⊢
    have hr_gt : rL < r := by
      have h := lt_of_lt_of_le hr (min_le_right _ _); linarith [(abs_lt.mp h).1]
    obtain ⟨w', hw', hww', hRw'⟩ := hmap r (lt_of_lt_of_le hr (min_le_left _ _))
    rw [hW_rH, hW_eq_of_root r w' hr_gt hw' hRw']; exact hww'
  have hev : ∀ᶠ r in 𝓝 rH, r ∈ Ioo rL 1 ∧ duopolyWofR M rL n r ∈ Ioo (max r M.a) 1 ∧
      br_cutoffPhi M rL r n (duopolyWofR M rL n r) = 0 ∧
      duopolyRofW M rL n (duopolyWofR M rL n r) = r := by
    obtain ⟨δ, hδ, hmap⟩ := hloc 1 zero_lt_one
    filter_upwards [Metric.ball_mem_nhds rH (lt_min hδ (lt_min (sub_pos.mpr hrLH) (sub_pos.mpr hrH1)))] with r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hr_in : r ∈ Ioo rL 1 := by
      have h2 := lt_of_lt_of_le hr (min_le_right _ _)
      have h2a := lt_of_lt_of_le h2 (min_le_left _ _)
      have h2b := lt_of_lt_of_le h2 (min_le_right _ _)
      exact ⟨by linarith [(abs_lt.mp h2a).1], by linarith [(abs_lt.mp h2b).2]⟩
    obtain ⟨w', hw', _, hRw'⟩ := hmap r (lt_of_lt_of_le hr (min_le_left _ _))
    have hW_eq := hW_eq_of_root r w' hr_in.1 hw' hRw'
    rw [hW_eq]
    have hwr : r < w' := by rw [← hRw']; exact hR_lt_id w' hw'
    exact ⟨hr_in, ⟨max_lt hwr (lt_of_le_of_lt (le_max_right _ _) hw'.1), hw'.2⟩,
      (hphi_iff r w' hw').mpr hRw', hRw'⟩
  exact ⟨hW_rH, hW_cont, hev⟩

/-- **Proposition S1.1 (`prop_dRH_exact`) — Exact Duopoly Seller-`H` Reserve Derivative & Finite-`n` Cut/Raise**:
For `M.m = 2`, `2 ≤ n`, `0 ≤ rL < rH < 1`, and interior cutoff `w ∈ (max rH M.a, 1)` solving
`br_cutoffPhi M rL rH n w = 0`:
1. The seller-`H` equilibrium revenue `r ↦ sellerRev (M.br_atN n) (br_spa r) (asymBaseVisit _ (duopolyWofR M rL n r)) (rivalIdx _)`
   is differentiable at `rH` with exact derivative
   `dR_H / dr_H = n * A(w)^(n-1) * (q_w * J_n - rH * A(w)) / (I_n + J_n)`.
2. Whenever `q_w * J_n < rH * A(w)` (i.e., `dR_H/dr_H < 0`), seller `H` strictly profits from a small
   reserve cut `r' ∈ (rL, rH)` (giving `HasProfitableDeviation`).
3. Whenever `rH * A(w) < q_w * J_n` (i.e., `dR_H/dr_H > 0`), seller `H` strictly profits from a small
   reserve increase `r' ∈ (rH, 1)` (giving `HasProfitableDeviation`). -/
theorem prop_dRH_exact (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rL rH w : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (hrH1 : rH < 1)
    (hw_rH : rH < w) (hw_a : M.a < w) (hw1 : w < 1) (hphi : br_cutoffPhi M rL rH n w = 0) :
    let Mn := M.br_atN n
    let dRH := (n : ℝ) * br_Ah M w ^ (n - 1) *
      (((1 - M.F w) / 2) * duopolyJn M rL n w - rH * br_Ah M w) /
      (duopolyIn n rH w + duopolyJn M rL n w)
    HasDerivAt (fun r => sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn)) dRH rH ∧
    (((1 - M.F w) / 2) * duopolyJn M rL n w < rH * br_Ah M w →
      dRH < 0 ∧ HasProfitableDeviation Mn (duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le)) ∧
    (rH * br_Ah M w < ((1 - M.F w) / 2) * duopolyJn M rL n w →
      0 < dRH ∧ HasProfitableDeviation Mn (duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le)) := by
  intro Mn dRH
  have hw_rL : rL < w := lt_trans hrLH hw_rH
  have hw_oo : w ∈ Ioo M.a 1 := ⟨hw_a, hw1⟩
  have hw0 : 0 < w := lt_of_le_of_lt M.ha0 hw_a
  have hApos : 0 < br_Ah M w := br_Ah_pos M hw0.le hw1.le
  have hfw : 0 < M.f w := M.hf_pos w (Ioo_subset_Icc_self hw_oo)
  obtain ⟨hW_rH, hW_cont, hev⟩ := duopolyWofR_local_inv M hn hrL0 hrLH hrH1 hw_rH hw_a hw1 hphi
  have hRw : duopolyRofW M rL n w = rH := by
    have h := hev.self_of_nhds; rw [hW_rH] at h; exact h.2.2.2
  have hR_d := duopolyRofW_hasDerivAt M hn hrL0 hw_rL hw_oo
  rw [hRw] at hR_d
  have hden_pos := duopolyRofW_deriv_pos M hn hrL0 hw_rL hw_oo
  rw [hRw] at hden_pos
  have hW_d : HasDerivAt (duopolyWofR M rL n)
      (((M.f w / (2 * br_Ah M w)) * (duopolyIn n rH w + duopolyJn M rL n w))⁻¹) rH := by
    apply HasDerivAt.of_local_left_inverse hW_cont (by rwa [hW_rH]) hden_pos.2.ne'
    filter_upwards [hev] with r hr; exact hr.2.2.2
  have hRHw_d := duopolyRHofW_hasDerivAt M hn hrL0 hw_rL hw_oo
  rw [hRw] at hRHw_d
  have hRHw_d' : HasDerivAt (fun t => duopolyRH_expr M n (duopolyRofW M rL n t) t)
      ((n : ℝ) * (M.f w / 2) * br_Ah M w ^ (n - 2) *
        (((1 - M.F w) / 2) * duopolyJn M rL n w - rH * br_Ah M w)) (duopolyWofR M rL n rH) := by
    rwa [hW_rH]
  have hcomp : HasDerivAt (fun r => duopolyRH_expr M n (duopolyRofW M rL n (duopolyWofR M rL n r)) (duopolyWofR M rL n r)) dRH rH := by
    have h := hRHw_d'.comp rH hW_d
    refine h.congr_deriv ?_
    dsimp [dRH]
    have hApow : br_Ah M w ^ (n - 2) * br_Ah M w = br_Ah M w ^ (n - 1) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [← hApow]
    field_simp [hApos.ne', hfw.ne', hden_pos.1.ne']
  have hderiv : HasDerivAt
      (fun r => sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn)) dRH rH := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hev] with r hr
    have hr0 : 0 ≤ r := le_trans hrL0 hr.1.1.le
    rw [duopolyRH_exact M hm hn hr0 hr.1.2 (lt_of_le_of_lt (le_max_left _ _) hr.2.1.1).le
      (lt_of_le_of_lt (le_max_right _ _) hr.2.1.1).le hr.2.1.2.le, hr.2.2.2]
  have hSR_base := duopoly_base_isSR_interior M hm hn hrL0 hrLH hrH1 hw_rH hw_a hw1 hphi
  have hMn_m : Mn.m = 2 := hm
  have hprof_dev : ∀ (r' : ℝ) (hr'0 : 0 ≤ r') (hr'1 : r' ≤ 1),
      (fun j => if j = rivalIdx Mn then SPA r' hr'0 hr'1
        else duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le j) =
      duopolySPAProfile Mn rL r' hrL0 (by linarith) hr'0 hr'1 := by
    intro r' hr'0 hr'1; funext j; unfold duopolySPAProfile
    by_cases hj : j = seller0 Mn
    · subst hj; rw [ite_eq_right (Ne.symm (rivalIdx_ne_seller0 Mn)), ite_eq_left rfl, ite_eq_left rfl]
    · rw [duopoly_eq_rivalIdx hMn_m hj, ite_eq_left rfl, ite_eq_right (rivalIdx_ne_seller0 Mn)]
  have hAt : duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le (rivalIdx Mn) =
      SPA rH (by linarith) hrH1.le := by
    unfold duopolySPAProfile; rw [ite_eq_right (rivalIdx_ne_seller0 Mn)]
  have hslope_all : Tendsto (fun r => (sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) -
      sellerRev Mn (br_spa rH) (asymBaseVisit Mn (duopolyWofR M rL n rH)) (rivalIdx Mn)) / (r - rH))
      (𝓝[≠] rH) (nhds dRH) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hderiv
    exact h.congr (fun r => slope_def_field _ _ _)
  refine ⟨hderiv, ?_, ?_⟩
  · intro hneg
    have hd_neg : dRH < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by positivity) (pow_pos hApos _)) (by linarith)) hden_pos.1
    refine ⟨hd_neg, ?_⟩
    have hslope : Tendsto (fun r => (sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) -
        sellerRev Mn (br_spa rH) (asymBaseVisit Mn (duopolyWofR M rL n rH)) (rivalIdx Mn)) / (r - rH))
        (𝓝[<] rH) (nhds dRH) :=
      hslope_all.mono_left (nhdsWithin_mono rH fun x (hx : x < rH) => ne_of_lt hx)
    have hlt_ev : ∀ᶠ r in 𝓝[<] rH, r ∈ Ioo rL rH ∧ duopolyWofR M rL n r ∈ Ioo (max r M.a) 1 ∧
        br_cutoffPhi M rL r n (duopolyWofR M rL n r) = 0 ∧
        sellerRev Mn (br_spa rH) (asymBaseVisit Mn w) (rivalIdx Mn) <
          sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) := by
      filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsLT hrLH, hslope.eventually (Iio_mem_nhds hd_neg)]
        with r hr hrl hsn
      refine ⟨hrl, hr.2.1, hr.2.2.1, ?_⟩
      rw [hW_rH] at hsn
      have hnum_pos : 0 < sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) -
          sellerRev Mn (br_spa rH) (asymBaseVisit Mn w) (rivalIdx Mn) := by
        have := (div_neg_iff.mp hsn); rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h1
        · exfalso; linarith [hrl.2]
      linarith
    obtain ⟨r', hr'l, hr'w, hr'phi, hr'rev⟩ := hlt_ev.exists
    have hr'0 : 0 ≤ r' := le_trans hrL0 hr'l.1.le
    have hr'1 : r' < 1 := lt_trans hr'l.2 hrH1
    have hSR_dev : IsSR Mn (fun j => if j = rivalIdx Mn then SPA r' hr'0 hr'1.le
        else duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le j)
        (asymBaseVisit Mn (duopolyWofR M rL n r')) := by
      rw [hprof_dev r' hr'0 hr'1.le]
      exact duopoly_base_isSR_interior M hm hn hrL0 hr'l.1 hr'1
        (lt_of_le_of_lt (le_max_left _ _) hr'w.1) (lt_of_le_of_lt (le_max_right _ _) hr'w.1) hr'w.2 hr'phi
    refine ⟨rivalIdx Mn, SPA r' hr'0 hr'1.le, asymBaseVisit Mn w, asymBaseVisit Mn (duopolyWofR M rL n r'),
      hSR_base, hSR_dev, ?_⟩
    rw [hAt, ← br_spa_eq (by linarith) hrH1.le, ← br_spa_eq hr'0 hr'1.le]; exact hr'rev
  · intro hpos
    have hd_pos : 0 < dRH :=
      div_pos (mul_pos (mul_pos (by positivity) (pow_pos hApos _)) (by linarith)) hden_pos.1
    refine ⟨hd_pos, ?_⟩
    have hslope : Tendsto (fun r => (sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) -
        sellerRev Mn (br_spa rH) (asymBaseVisit Mn (duopolyWofR M rL n rH)) (rivalIdx Mn)) / (r - rH))
        (𝓝[>] rH) (nhds dRH) :=
      hslope_all.mono_left (nhdsWithin_mono rH fun x (hx : rH < x) => ne_of_gt hx)
    have hgt_ev : ∀ᶠ r in 𝓝[>] rH, r ∈ Ioo rH 1 ∧ duopolyWofR M rL n r ∈ Ioo (max r M.a) 1 ∧
        br_cutoffPhi M rL r n (duopolyWofR M rL n r) = 0 ∧
        sellerRev Mn (br_spa rH) (asymBaseVisit Mn w) (rivalIdx Mn) <
          sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) := by
      filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsGT hrH1, hslope.eventually (Ioi_mem_nhds hd_pos)]
        with r hr hrg hsp
      refine ⟨hrg, hr.2.1, hr.2.2.1, ?_⟩
      rw [hW_rH] at hsp
      have hnum_pos : 0 < sellerRev Mn (br_spa r) (asymBaseVisit Mn (duopolyWofR M rL n r)) (rivalIdx Mn) -
          sellerRev Mn (br_spa rH) (asymBaseVisit Mn w) (rivalIdx Mn) :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hrg.1)).mp hsp
      linarith
    obtain ⟨r', hr'g, hr'w, hr'phi, hr'rev⟩ := hgt_ev.exists
    have hr'0 : 0 ≤ r' := le_trans hrL0 (lt_trans hrLH hr'g.1).le
    have hSR_dev : IsSR Mn (fun j => if j = rivalIdx Mn then SPA r' hr'0 hr'g.2.le
        else duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1.le j)
        (asymBaseVisit Mn (duopolyWofR M rL n r')) := by
      rw [hprof_dev r' hr'0 hr'g.2.le]
      exact duopoly_base_isSR_interior M hm hn hrL0 (lt_trans hrLH hr'g.1) hr'g.2
        (lt_of_le_of_lt (le_max_left _ _) hr'w.1) (lt_of_le_of_lt (le_max_right _ _) hr'w.1) hr'w.2 hr'phi
    refine ⟨rivalIdx Mn, SPA r' hr'0 hr'g.2.le, asymBaseVisit Mn w, asymBaseVisit Mn (duopolyWofR M rL n r'),
      hSR_base, hSR_dev, ?_⟩
    rw [hAt, ← br_spa_eq (by linarith) hrH1.le, ← br_spa_eq hr'0 hr'g.2.le]; exact hr'rev

/-- Uniform sandwich bound on `∫_{rL}^w (F_L(v; w) / A(w))^(k - 1) dv` via FTC:
for any `k ≥ 2`, `0 ≤ rL ≤ w ≤ 1`, `M.a < w`, and any `v_lo ∈ [max rL M.a, w]` where `f ∈ [f_lo, f_hi]` on `[v_lo, w]`,
gives both upper and lower bounds in terms of `α := F_L(rL; w) / A(w)`. -/
private lemma duopoly_pow_ratio_bounds (M : Market) {k : ℕ} (hk : 2 ≤ k)
    {rL v_lo w f_lo f_hi : ℝ} (hrL0 : 0 ≤ rL) (hv_rL : rL ≤ v_lo) (hv_a : M.a ≤ v_lo)
    (hvw : v_lo ≤ w) (hw1 : w ≤ 1)
    (hflo_pos : 0 < f_lo) (hf_lo : ∀ v ∈ Icc v_lo w, f_lo ≤ M.f v)
    (hf_hi : ∀ v ∈ Icc v_lo w, M.f v ≤ f_hi) :
    let A := br_Ah M w
    let q := (1 - M.F w) / 2
    let I_lo := ∫ v in rL..v_lo, ((q + M.F v) / A) ^ (k - 1)
    let I_hi := ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1)
    (A / f_hi) * (1 - ((q + M.F v_lo) / A) ^ k) ≤ (k : ℝ) * I_hi ∧
    (k : ℝ) * I_hi ≤ (A / f_lo) * (1 - ((q + M.F v_lo) / A) ^ k) ∧
    ∫ v in rL..w, ((q + M.F v) / A) ^ (k - 1) = I_lo + I_hi := by
  intro A q I_lo I_hi
  have hw0 : 0 ≤ w := le_trans M.ha0 (le_trans hv_a hvw)
  have hApos : 0 < A := br_Ah_pos M hw0 hw1
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hGc : ContinuousOn (fun v => (q + M.F v) / A) (Icc 0 1) :=
    (continuousOn_const.add hFc).div_const A
  have hGnn : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ (q + M.F v) / A := fun v hv => by
    have hF1 := (br_F_mem_Icc_zero_one M ⟨hw0, hw1⟩).2
    have hFv := (br_F_mem_Icc_zero_one M hv).1
    exact div_nonneg (by dsimp [q]; linarith) hApos.le
  have hG_w : (q + M.F w) / A = 1 := by
    have hnum : q + M.F w = A := by dsimp [q, A]; unfold br_Ah; ring
    rw [hnum, div_self hApos.ne']
  have hfc : ContinuousOn M.f (Icc v_lo w) := M.hf_cont.mono (Icc_subset_Icc hv_a hw1)
  have hGk : ContinuousOn (fun v => ((q + M.F v) / A) ^ (k - 1)) (Icc v_lo w) :=
    (hGc.mono (Icc_subset_Icc (le_trans M.ha0 hv_a) hw1)).pow (k - 1)
  have hFTC : 1 - ((q + M.F v_lo) / A) ^ k =
      ((k : ℝ) / A) * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v := by
    have hderiv : ∀ v ∈ Ioo v_lo w, HasDerivAt (fun t => ((q + M.F t) / A) ^ k)
        (((k : ℝ) / A) * (((q + M.F v) / A) ^ (k - 1) * M.f v)) v := by
      intro v hv
      have hd := (((M.hF_deriv_open v ⟨lt_of_le_of_lt hv_a hv.1, lt_of_lt_of_le hv.2 hw1⟩).const_add q).div_const A).pow k
      convert hd using 1; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvw
      ((hGc.mono (Icc_subset_Icc (le_trans M.ha0 hv_a) hw1)).pow k) hderiv
      ((continuousOn_const.mul (hGk.mul hfc)).mono (by rw [uIcc_of_le hvw])).intervalIntegrable
    simp only [Pi.pow_apply] at h
    rw [hG_w, one_pow, intervalIntegral.integral_const_mul] at h
    exact h.symm
  have hi_G : IntervalIntegrable (fun v => ((q + M.F v) / A) ^ (k - 1)) volume v_lo w :=
    (hGk.mono (by rw [uIcc_of_le hvw])).intervalIntegrable
  have hi_Gf : IntervalIntegrable (fun v => ((q + M.F v) / A) ^ (k - 1) * M.f v) volume v_lo w :=
    ((hGk.mul hfc).mono (by rw [uIcc_of_le hvw])).intervalIntegrable
  have hlo : f_lo * I_hi ≤ ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hvw (hi_G.const_mul f_lo) hi_Gf
      (fun v hv => by
        rw [mul_comm f_lo]
        exact mul_le_mul_of_nonneg_left (hf_lo v hv)
          (pow_nonneg (hGnn v ⟨le_trans M.ha0 (le_trans hv_a hv.1), le_trans hv.2 hw1⟩) _))
  have hhi : ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v ≤ f_hi * I_hi := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hvw hi_Gf (hi_G.const_mul f_hi)
      (fun v hv => by
        rw [mul_comm f_hi]
        exact mul_le_mul_of_nonneg_left (hf_hi v hv)
          (pow_nonneg (hGnn v ⟨le_trans M.ha0 (le_trans hv_a hv.1), le_trans hv.2 hw1⟩) _))
  have hfhi_pos : 0 < f_hi := lt_of_lt_of_le hflo_pos (le_trans (hf_lo v_lo (left_mem_Icc.mpr hvw)) (hf_hi v_lo (left_mem_Icc.mpr hvw)))
  have hsplit : ∫ v in rL..w, ((q + M.F v) / A) ^ (k - 1) = I_lo + I_hi :=
    (intervalIntegral.integral_add_adjacent_intervals
      (((hGc.pow (k - 1)).mono (by rw [uIcc_of_le hv_rL]; exact Icc_subset_Icc hrL0 (le_trans hvw hw1))).intervalIntegrable)
      hi_G).symm
  refine ⟨?_, ?_, hsplit⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hfhi_pos, hFTC]
    have heq : A * ((k : ℝ) / A * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v) =
        (k : ℝ) * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v := by field_simp [hApos.ne']
    rw [heq]; have : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc (k : ℝ) * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v
        ≤ (k : ℝ) * (f_hi * I_hi) := mul_le_mul_of_nonneg_left hhi this
      _ = (k : ℝ) * I_hi * f_hi := by ring
  · rw [div_mul_eq_mul_div, le_div_iff₀ hflo_pos, hFTC]
    have heq : A * ((k : ℝ) / A * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v) =
        (k : ℝ) * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v := by field_simp [hApos.ne']
    rw [heq]; have : (0 : ℝ) ≤ (k : ℝ) := by positivity
    calc (k : ℝ) * I_hi * f_lo = (k : ℝ) * (f_lo * I_hi) := by ring
      _ ≤ (k : ℝ) * ∫ v in v_lo..w, ((q + M.F v) / A) ^ (k - 1) * M.f v := mul_le_mul_of_nonneg_left hlo this

/-- Helper: if `α_k ^ (ns k) → 1 - τ`, then `α_k ^ (ns k - d) → 1 - τ` for `d ≤ 1`. -/
private lemma duopoly_alpha_pow_shift (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL w : ℕ → ℝ} {rH τ : ℝ} (haH : M.a < rH) (hw_lim : Tendsto w atTop (nhds rH))
    (hrL_dom : ∀ᶠ k in atTop, 0 ≤ rL k ∧ rL k < w k ∧ w k < 1)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) (d : ℕ) (hd : d ≤ 1) :
    Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k - d))
      atTop (nhds (1 - τ)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · simpa using hα_lim
  · by_cases h1τ : 1 - τ ≤ 0
    · have h1τ0 : 1 - τ = 0 := by
        have hnn : 0 ≤ 1 - τ := ge_of_tendsto hα_lim (by
          filter_upwards [hrL_dom, hw_lim.eventually (Ioi_mem_nhds haH)] with k hk hwa
          have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) hk.2.2.le
          have hFw := (br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 hwa.le, hk.2.2.le⟩).2
          have hFr := (br_F_mem_Icc_zero_one M ⟨hk.1, le_trans hk.2.1.le hk.2.2.le⟩).1
          exact pow_nonneg (div_nonneg (by linarith) hApos.le) _)
        linarith
      rw [h1τ0] at hα_lim ⊢
      rw [Metric.tendsto_nhds]; intro ε hε
      have hhalf : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (n - 1))) atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_sub_atTop_nat 1)
      filter_upwards [hrL_dom, hw_lim.eventually (Ioi_mem_nhds haH), hns.eventually (eventually_ge_atTop 2),
        Metric.tendsto_nhds.mp hα_lim (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp (hhalf.comp hns) ε hε] with k hk hwa hnk hαn hh
      set α := ((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)
      have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) hk.2.2.le
      have hα_nn : 0 ≤ α := div_nonneg (by linarith [(br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 hwa.le, hk.2.2.le⟩).2,
        (br_F_mem_Icc_zero_one M ⟨hk.1, le_trans hk.2.1.le hk.2.2.le⟩).1]) hApos.le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα_nn _)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hα_nn _)] at hαn
      rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hh
      by_cases hαhalf : α ≤ 1 / 2
      · exact lt_of_le_of_lt (pow_le_pow_left₀ hα_nn hαhalf _) hh
      · push Not at hαhalf
        have hpow : α ^ (ns k) = α ^ (ns k - 1) * α := by rw [← pow_succ, show ns k - 1 + 1 = ns k by omega]
        have h1 : (1 / 2) * α ^ (ns k - 1) ≤ α ^ (ns k) := by
          rw [hpow, mul_comm]; exact mul_le_mul_of_nonneg_left hαhalf.le (pow_nonneg hα_nn _)
        linarith
    · push Not at h1τ
      have hα_to1 : Tendsto (fun k => ((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) atTop (nhds 1) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
        have hpow_0 : Tendsto (fun n : ℕ => (1 - min δ (1 / 2)) ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [min_le_right δ (1 / 2)]) (by linarith)
        filter_upwards [hrL_dom, hw_lim.eventually (Ioi_mem_nhds haH),
          hα_lim.eventually (Ioi_mem_nhds (by linarith : (1 - τ) / 2 < 1 - τ)),
          (hpow_0.comp hns).eventually (Iio_mem_nhds (half_pos h1τ))] with k hk hwa hgt hlt
        set α := ((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)
        have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) hk.2.2.le
        have hα_nn : 0 ≤ α := div_nonneg (by linarith [(br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 hwa.le, hk.2.2.le⟩).2,
          (br_F_mem_Icc_zero_one M ⟨hk.1, le_trans hk.2.1.le hk.2.2.le⟩).1]) hApos.le
        have hα_le1 : α ≤ 1 := (div_le_one hApos).mpr (by
          have := br_F_monotoneOn_zero_one M ⟨hk.1, le_trans hk.2.1.le hk.2.2.le⟩
            ⟨le_trans M.ha0 hwa.le, hk.2.2.le⟩ hk.2.1.le
          unfold br_Ah; linarith)
        have hα_gt : 1 - min δ (1 / 2) < α := by
          by_contra hle; push Not at hle
          have := pow_le_pow_left₀ hα_nn hle (ns k)
          simp only [Function.comp_apply] at hlt; linarith
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [min_le_left δ (1 / 2)], by linarith⟩
      have hdiv := hα_lim.div hα_to1 one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [hns.eventually (eventually_ge_atTop 2),
        hα_to1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hnk hpos
      set α := ((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)
      have hpow : α ^ (ns k) = α ^ (ns k - 1) * α := by rw [← pow_succ, show ns k - 1 + 1 = ns k by omega]
      simp only [Pi.div_apply]
      change α ^ (ns k) / α = α ^ (ns k - 1)
      rw [hpow, mul_div_cancel_right₀ _ (by linarith)]

/-- Core step of `duopoly_IJ_limit_general`: `((ns k - d) * ∫ (F_L/A)^(ns k - d - 1)) / A → τ / f(rH)` for `d ≤ 1`. -/
private lemma duopoly_IJ_limit_step (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL w : ℕ → ℝ} {rH τ : ℝ} (haH : M.a < rH) (hrH1 : rH < 1)
    (hw_lim : Tendsto w atTop (nhds rH))
    (hrL_dom : ∀ᶠ k in atTop, 0 ≤ rL k ∧ rL k < w k ∧ w k < 1)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) (d : ℕ) (hd : d ≤ 1) :
    Tendsto (fun k => ((ns k - d : ℕ) : ℝ) *
        (∫ v in rL k..w k, (((1 - M.F (w k)) / 2 + M.F v) / br_Ah M (w k)) ^ (ns k - d - 1)) /
        br_Ah M (w k)) atTop (nhds (τ / M.f rH)) := by
  have hfH : 0 < M.f rH := M.hf_pos rH ⟨haH.le, hrH1.le⟩
  have hα_d := duopoly_alpha_pow_shift M hns haH hw_lim hrL_dom hα_lim d hd
  rw [Metric.tendsto_nhds]; intro ε hε
  let ηf := min (M.f rH / 2) (ε * M.f rH ^ 2 / 16)
  have hηf : 0 < ηf := lt_min (by positivity) (by positivity)
  have hf_lo_pos : 0 < M.f rH - ηf := by linarith [min_le_left (M.f rH / 2) (ε * M.f rH ^ 2 / 16)]
  obtain ⟨δf, hδf, hfc⟩ := Metric.continuousWithinAt_iff.mp (M.hf_cont rH ⟨haH.le, hrH1.le⟩) ηf hηf
  let δ := min (δf / 2) (min ((rH - M.a) / 2) ((1 - rH) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have hδ_a : M.a < rH - δ := by linarith [le_trans (min_le_right (δf / 2) _) (min_le_left ((rH - M.a) / 2) ((1 - rH) / 2))]
  have hδ_1 : rH - δ / 2 < 1 := by linarith [le_trans (min_le_right (δf / 2) _) (min_le_right ((rH - M.a) / 2) ((1 - rH) / 2))]
  have hF_gap : M.F (rH - δ) < M.F (rH - δ / 2) :=
    M.F_strictMonoOn ⟨hδ_a.le, by linarith⟩ ⟨by linarith [hδ_a, hδ], hδ_1.le⟩ (by linarith)
  set g := M.F (rH - δ / 2) - M.F (rH - δ)
  have hg : 0 < g := sub_pos.mpr hF_gap
  have hg1 : g < 1 := by
    have h1 := (M.F_mem_Icc ⟨by linarith [hδ_a, hδ], hδ_1.le⟩).2
    have h0 : 0 < M.F (rH - δ) := by
      rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨hδ_a.le, by linarith⟩ hδ_a
    dsimp [g]; linarith
  have hdec1 : Tendsto (fun n : ℕ => ((n : ℝ) * (1 - g) ^ (n - 2))) atTop (nhds 0) := by
    have h := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := 1 - g) (by linarith) (by linarith)
    have h2 := h.div_const ((1 - g) ^ 2)
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [pow_one]
    have hp : (1 - g) ^ n = (1 - g) ^ (n - 2) * (1 - g) ^ 2 := by rw [← pow_add, show n - 2 + 2 = n by omega]
    rw [hp]; field_simp [pow_ne_zero 2 (by linarith : 1 - g ≠ 0)]
  have hdec2 : Tendsto (fun n : ℕ => (1 - g) ^ (n - 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).comp (tendsto_sub_atTop_nat 1)
  filter_upwards [hrL_dom, hns.eventually (eventually_ge_atTop 3),
    Metric.tendsto_nhds.mp hw_lim (δ / 2) (half_pos hδ),
    Metric.tendsto_nhds.mp hα_d (min (ε * M.f rH / 8) (1 / 2)) (lt_min (by positivity) (by norm_num)),
    (hdec1.comp hns).eventually (Iio_mem_nhds (by positivity : 0 < ε / 8)),
    (hdec2.comp hns).eventually (Iio_mem_nhds (by positivity : 0 < ε * M.f rH / 8))]
    with k hk hnk hwk hαk hd1 hd2
  set n := ns k - d
  have hn2 : 2 ≤ n := by omega
  have hwk_gt : rH - δ / 2 < w k := by rw [Real.dist_eq, abs_lt] at hwk; linarith
  have hwk_lt : w k < rH + δ / 2 := by rw [Real.dist_eq, abs_lt] at hwk; linarith
  set v_lo := max (rL k) (rH - δ)
  have hv_lo_a : M.a ≤ v_lo := le_trans hδ_a.le (le_max_right _ _)
  have hv_lo_w : v_lo ≤ w k := max_le hk.2.1.le (by linarith)
  have hwa : M.a ≤ w k := le_trans hv_lo_a hv_lo_w
  have hf_win : ∀ v ∈ Icc v_lo (w k), M.f rH - ηf ≤ M.f v ∧ M.f v ≤ M.f rH + ηf := by
    intro v hv
    have hdist : dist v rH < δf := by
      rw [Real.dist_eq, abs_lt]
      have hδle : δ ≤ δf / 2 := min_le_left _ _
      have h1 : rH - δ ≤ v := le_trans (le_max_right _ _) hv.1
      exact ⟨by linarith, by linarith [hv.2]⟩
    have h := hfc ⟨le_trans hv_lo_a hv.1, le_trans hv.2 hk.2.2.le⟩ hdist
    rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
  set A := br_Ah M (w k)
  set q := (1 - M.F (w k)) / 2
  have hApos : 0 < A := br_Ah_pos M (le_trans M.ha0 hwa) hk.2.2.le
  have hAb := br_Ah_bounds M (le_trans M.ha0 hwa) hk.2.2.le
  have hq_nn : 0 ≤ q := by dsimp [q]; linarith [(M.F_mem_Icc ⟨hwa, hk.2.2.le⟩).2]
  have hbd := duopoly_pow_ratio_bounds M hn2 hk.1 (le_max_left _ _) hv_lo_a hv_lo_w hk.2.2.le
    hf_lo_pos (fun v hv => (hf_win v hv).1) (fun v hv => (hf_win v hv).2)
  have htail_Ilo : 0 ≤ ((n : ℝ) * ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1)) / A ∧
      ((n : ℝ) * ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1)) / A < ε / 4 := by
    by_cases hcmp : rH - δ ≤ rL k
    · have heq : v_lo = rL k := max_eq_left hcmp
      rw [heq, intervalIntegral.integral_same, mul_zero, zero_div]; exact ⟨le_rfl, by positivity⟩
    · push Not at hcmp
      have heq : v_lo = rH - δ := max_eq_right hcmp.le
      have hF_vlo_le : M.F (rH - δ) ≤ M.F (w k) - g := by
        have h1 : M.F (rH - δ / 2) ≤ M.F (w k) :=
          M.F_strictMonoOn.monotoneOn ⟨by linarith [hδ_a, hδ], hδ_1.le⟩ ⟨hwa, hk.2.2.le⟩ hwk_gt.le
        dsimp [g]; linarith
      have hpt : ∀ v ∈ Icc (rL k) v_lo, 0 ≤ ((q + M.F v) / A) ^ (n - 1) ∧
          ((q + M.F v) / A) ^ (n - 1) ≤ (1 - g) ^ (ns k - 2) := by
        intro v hv
        have hFv_le : M.F v ≤ M.F (rH - δ) := by
          rw [← heq]
          exact br_F_monotoneOn_zero_one M ⟨le_trans hk.1 hv.1, le_trans hv.2 (le_trans hv_lo_w hk.2.2.le)⟩
            ⟨le_trans M.ha0 hv_lo_a, le_trans hv_lo_w hk.2.2.le⟩ hv.2
        have hqF_nn : 0 ≤ q + M.F v := by
          linarith [hq_nn, (br_F_mem_Icc_zero_one M ⟨le_trans hk.1 hv.1, le_trans hv.2 (le_trans hv_lo_w hk.2.2.le)⟩).1]
        have hrat : (q + M.F v) / A ≤ 1 - g := by
          rw [div_le_iff₀ hApos]
          have hA_eq : A = q + M.F (w k) := by dsimp [A, q]; unfold br_Ah; ring
          have h1 : q + M.F v ≤ A - g := by linarith [hA_eq, hFv_le, hF_vlo_le]
          nlinarith only [h1, hAb.2, hg]
        refine ⟨pow_nonneg (div_nonneg hqF_nn hApos.le) _, ?_⟩
        exact le_trans (pow_le_pow_left₀ (div_nonneg hqF_nn hApos.le) hrat _)
          (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega))
      have hI_nn : 0 ≤ ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1) :=
        intervalIntegral.integral_nonneg (le_max_left _ _) (fun v hv => (hpt v hv).1)
      have hI_le : ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1) ≤ (1 - g) ^ (ns k - 2) := by
        have hc : ∫ _ in rL k..v_lo, (1 - g) ^ (ns k - 2) ∂volume = (v_lo - rL k) * (1 - g) ^ (ns k - 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hle1 : v_lo - rL k ≤ 1 := by linarith [hk.1, hv_lo_w, hk.2.2]
        have h1 : ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1) ≤ (v_lo - rL k) * (1 - g) ^ (ns k - 2) := by
          rw [← hc]
          exact intervalIntegral.integral_mono_on (le_max_left _ _)
            ((((continuousOn_const.add (br_F_continuousOn_zero_one M)).div_const A).pow (n - 1)).mono
              (by rw [uIcc_of_le (le_max_left _ _)]; exact Icc_subset_Icc hk.1 (le_trans hv_lo_w hk.2.2.le))).intervalIntegrable
            intervalIntegrable_const (fun v hv => (hpt v hv).2)
        have hgnn : 0 ≤ (1 - g) ^ (ns k - 2) := pow_nonneg (by linarith) _
        exact le_trans h1 (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 hgnn)
      refine ⟨div_nonneg (mul_nonneg (by positivity) hI_nn) hApos.le, ?_⟩
      have hns_ge : (n : ℝ) ≤ (ns k : ℝ) := by exact_mod_cast Nat.sub_le (ns k) d
      have h2A : (n : ℝ) * ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1) ≤ (ns k : ℝ) * (1 - g) ^ (ns k - 2) :=
        mul_le_mul hns_ge hI_le hI_nn (by positivity)
      rw [div_lt_iff₀ hApos]
      simp only [Function.comp_apply] at hd1
      nlinarith only [h2A, hd1, hAb.1, hε]
  have hvlo_pow_diff : |((q + M.F v_lo) / A) ^ n - ((q + M.F (rL k)) / A) ^ n| < ε * M.f rH / 8 := by
    by_cases hcmp : rH - δ ≤ rL k
    · have heq : v_lo = rL k := max_eq_left hcmp
      rw [heq, sub_self, abs_zero]; positivity
    · push Not at hcmp
      have heq : v_lo = rH - δ := max_eq_right hcmp.le
      have hF_vlo_le : M.F (rH - δ) ≤ M.F (w k) - g := by
        have h1 : M.F (rH - δ / 2) ≤ M.F (w k) :=
          M.F_strictMonoOn.monotoneOn ⟨by linarith [hδ_a, hδ], hδ_1.le⟩ ⟨hwa, hk.2.2.le⟩ hwk_gt.le
        dsimp [g]; linarith
      have hA_eq : A = q + M.F (w k) := by dsimp [A, q]; unfold br_Ah; ring
      have hrat_vlo : (q + M.F v_lo) / A ≤ 1 - g := by
        rw [heq, div_le_iff₀ hApos]; nlinarith only [hA_eq, hF_vlo_le, hAb.2, hg]
      have hrat_rL : (q + M.F (rL k)) / A ≤ (q + M.F v_lo) / A := by
        apply div_le_div_of_nonneg_right _ hApos.le
        have := br_F_monotoneOn_zero_one M ⟨hk.1, le_trans hk.2.1.le hk.2.2.le⟩
          ⟨le_trans M.ha0 hv_lo_a, le_trans hv_lo_w hk.2.2.le⟩ (le_max_left _ _)
        linarith
      have hrat_nn : 0 ≤ (q + M.F (rL k)) / A := div_nonneg (by
        linarith [hq_nn, (br_F_mem_Icc_zero_one M ⟨hk.1, le_trans hk.2.1.le hk.2.2.le⟩).1]) hApos.le
      have hp1 : ((q + M.F (rL k)) / A) ^ n ≤ ((q + M.F v_lo) / A) ^ n := pow_le_pow_left₀ hrat_nn hrat_rL _
      have hp2 : ((q + M.F v_lo) / A) ^ n ≤ (1 - g) ^ (ns k - 1) :=
        le_trans (pow_le_pow_left₀ (le_trans hrat_nn hrat_rL) hrat_vlo _)
          (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega))
      rw [abs_of_nonneg (sub_nonneg.mpr hp1)]
      simp only [Function.comp_apply] at hd2
      linarith only [hp2, hd2, pow_nonneg hrat_nn n]
  set T := 1 - ((q + M.F v_lo) / A) ^ n
  have hT_near : |T - τ| < ε * M.f rH / 4 := by
    rw [Real.dist_eq] at hαk
    have h1 : |((q + M.F (rL k)) / A) ^ n - (1 - τ)| < ε * M.f rH / 8 := lt_of_lt_of_le hαk (min_le_left _ _)
    have hT_eq : T - τ = -(((q + M.F v_lo) / A) ^ n - ((q + M.F (rL k)) / A) ^ n) -
        (((q + M.F (rL k)) / A) ^ n - (1 - τ)) := by dsimp [T]; ring
    rw [hT_eq]
    have htri := abs_sub (-(((q + M.F v_lo) / A) ^ n - ((q + M.F (rL k)) / A) ^ n))
      (((q + M.F (rL k)) / A) ^ n - (1 - τ))
    rw [abs_neg] at htri; linarith only [htri, hvlo_pow_diff, h1]
  have hFvlo_nn : 0 ≤ M.F v_lo := (br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 hv_lo_a, le_trans hv_lo_w hk.2.2.le⟩).1
  have hrat_vlo_nn : 0 ≤ (q + M.F v_lo) / A := div_nonneg (by linarith) hApos.le
  have hT_nn : 0 ≤ T := by
    dsimp [T]; apply sub_nonneg.mpr
    have hrat_le1 : (q + M.F v_lo) / A ≤ 1 := (div_le_one hApos).mpr (by
      have := br_F_monotoneOn_zero_one M ⟨le_trans M.ha0 hv_lo_a, le_trans hv_lo_w hk.2.2.le⟩
        ⟨le_trans M.ha0 hwa, hk.2.2.le⟩ hv_lo_w
      dsimp [A, q]; unfold br_Ah; linarith)
    exact pow_le_one₀ hrat_vlo_nn hrat_le1
  have hT_le1 : T ≤ 1 := by dsimp [T]; linarith [pow_nonneg hrat_vlo_nn n]
  have hIhi_lo : T / (M.f rH + ηf) ≤ ((n : ℝ) * ∫ v in v_lo..w k, ((q + M.F v) / A) ^ (n - 1)) / A := by
    rw [le_div_iff₀ hApos]
    have h1 : A / (M.f rH + ηf) * T ≤ (n : ℝ) * ∫ v in v_lo..w k, ((q + M.F v) / A) ^ (n - 1) := hbd.1
    linarith only [h1, show T / (M.f rH + ηf) * A = A / (M.f rH + ηf) * T by ring]
  have hIhi_hi : ((n : ℝ) * ∫ v in v_lo..w k, ((q + M.F v) / A) ^ (n - 1)) / A ≤ T / (M.f rH - ηf) := by
    rw [div_le_iff₀ hApos]
    have h2 : (n : ℝ) * ∫ v in v_lo..w k, ((q + M.F v) / A) ^ (n - 1) ≤ A / (M.f rH - ηf) * T := hbd.2.1
    linarith only [h2, show T / (M.f rH - ηf) * A = A / (M.f rH - ηf) * T by ring]
  have hTf_hi : T / (M.f rH - ηf) - T / M.f rH ≤ ε / 4 := by
    rw [div_sub_div _ _ hf_lo_pos.ne' hfH.ne', div_le_iff₀ (mul_pos hf_lo_pos hfH)]
    have hnum : T * M.f rH - (M.f rH - ηf) * T = T * ηf := by ring
    rw [hnum]
    have h1 : T * ηf ≤ ηf := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT_le1 hηf.le
    have h2 : ηf ≤ ε * M.f rH ^ 2 / 16 := min_le_right _ _
    have h3 : M.f rH / 2 ≤ M.f rH - ηf := by linarith [min_le_left (M.f rH / 2) (ε * M.f rH ^ 2 / 16)]
    have h4 : M.f rH ^ 2 / 2 ≤ (M.f rH - ηf) * M.f rH := by nlinarith only [h3, hfH]
    nlinarith only [h1, h2, h4, hε, hfH]
  have hTf_lo : T / M.f rH - T / (M.f rH + ηf) ≤ ε / 4 := by
    rw [div_sub_div _ _ hfH.ne' (by positivity), div_le_iff₀ (mul_pos hfH (by positivity))]
    have hnum : T * (M.f rH + ηf) - M.f rH * T = T * ηf := by ring
    rw [hnum]
    have h1 : T * ηf ≤ ηf := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT_le1 hηf.le
    have h2 : ηf ≤ ε * M.f rH ^ 2 / 16 := min_le_right _ _
    have h4 : M.f rH ^ 2 ≤ M.f rH * (M.f rH + ηf) := by nlinarith only [hfH, hηf]
    nlinarith only [h1, h2, h4, hε, hfH]
  have hTτ_div : |T / M.f rH - τ / M.f rH| < ε / 4 := by
    rw [← sub_div, abs_div, abs_of_pos hfH, div_lt_iff₀ hfH]; linarith only [hT_near]
  have hsp : ((n : ℝ) * ∫ v in rL k..w k, ((q + M.F v) / A) ^ (n - 1)) / A =
      ((n : ℝ) * ∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1)) / A +
      ((n : ℝ) * ∫ v in v_lo..w k, ((q + M.F v) / A) ^ (n - 1)) / A := by
    have hs : ∫ v in rL k..w k, ((q + M.F v) / A) ^ (n - 1) =
        (∫ v in rL k..v_lo, ((q + M.F v) / A) ^ (n - 1)) +
        ∫ v in v_lo..w k, ((q + M.F v) / A) ^ (n - 1) := hbd.2.2
    rw [hs]; ring
  rw [Real.dist_eq, hsp, abs_lt]
  rw [abs_lt] at hTτ_div
  constructor <;> linarith only [htail_Ilo.1, htail_Ilo.2, hIhi_lo, hIhi_hi, hTf_hi, hTf_lo, hTτ_div.1, hTτ_div.2, hε]

/-- Universal asymptotic limit of `I_k / A(w_k)` and `J_k / A(w_k)` along ANY strictly increasing
buyer-count sequence `ns : ℕ → ℕ` with `w_k → rH ∈ (M.a, 1)` and `α_k ^ (ns k) → 1 - τ`:
both `(ns k - 1) * ∫_{rL k}^{w k} (F_L/A)^(ns k - 1) / A(w k)` AND `J_k / A(w k)` converge to `τ / M.f rH`! -/
private lemma duopoly_IJ_limit_general (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL w : ℕ → ℝ} {rH τ : ℝ} (haH : M.a < rH) (hrH1 : rH < 1)
    (hw_lim : Tendsto w atTop (nhds rH))
    (hrL_dom : ∀ᶠ k in atTop, 0 ≤ rL k ∧ rL k < w k ∧ w k < 1)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) :
    Tendsto (fun k => ((ns k : ℝ) - 1) * (∫ v in rL k..w k, (((1 - M.F (w k)) / 2 + M.F v) / br_Ah M (w k)) ^ (ns k - 1)) /
        br_Ah M (w k)) atTop (nhds (τ / M.f rH)) ∧
    Tendsto (fun k => duopolyJn M (rL k) (ns k) (w k) / br_Ah M (w k)) atTop (nhds (τ / M.f rH)) := by
  have hmain := duopoly_IJ_limit_step M hns haH hrH1 hw_lim hrL_dom hα_lim
  have hrat : Tendsto (fun k => ((ns k : ℝ) - 1) / (ns k : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hns))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hns.eventually (eventually_ge_atTop 1)] with k hk
    have hpos : (0 : ℝ) < (ns k : ℝ) := by positivity
    simp only [Function.comp_apply]; field_simp [hpos.ne']
  have h1 : Tendsto (fun k => ((ns k : ℝ) - 1) *
      (∫ v in rL k..w k, (((1 - M.F (w k)) / 2 + M.F v) / br_Ah M (w k)) ^ (ns k - 1)) /
      br_Ah M (w k)) atTop (nhds (τ / M.f rH)) := by
    have h := (hmain 0 (by omega)).mul hrat
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [hns.eventually (eventually_ge_atTop 1)] with k hk
    have hpos : (0 : ℝ) < (ns k : ℝ) := by positivity
    simp only [Nat.sub_zero]; field_simp [hpos.ne']
  have h2 : Tendsto (fun k => duopolyJn M (rL k) (ns k) (w k) / br_Ah M (w k)) atTop (nhds (τ / M.f rH)) := by
    refine (hmain 1 le_rfl).congr' ?_
    filter_upwards [hns.eventually (eventually_ge_atTop 2)] with k hk
    unfold duopolyJn
    have h1c : ((ns k - 1 : ℕ) : ℝ) = (ns k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h2c : ns k - 1 - 1 = ns k - 2 := by omega
    rw [h1c, h2c]
  exact ⟨h1, h2⟩

/-- **Proposition S1.1 Asymptotic Limit & Both Sign Corollaries (`prop_dRH_asym_limit`)**:
For `M.m = 2`, sequences `rL_n < rH_n → rH ∈ (M.a, 1)` with interior cutoffs `w_n → rH` and
`(((1 - M.F w_n)/2 + M.F (rL_n)) / br_Ah M w_n)^n → 0` (in particular whenever `rL_n → rL < rH`):
1. `(dR_H/dr_H) / ((n / 2) * f(w_n) * A(w_n)^(n - 1)) → -M.psi rH`.
2. If `M.psi rH < 0`, then `dR_H/dr_H > 0` eventually (seller `H` strictly gains by raising reserve).
3. If `M.psi rH > 0`, then `dR_H/dr_H < 0` eventually (seller `H` strictly gains by cutting reserve). -/
theorem prop_dRH_asym_limit (M : Market) (hm : M.m = 2)
    {rL rH w : ℕ → ℝ} {rH_lim : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1)
    (hrH_lim : Tendsto rH atTop (nhds rH_lim)) (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ n in atTop, 2 ≤ n ∧ 0 ≤ rL n ∧ rL n < rH n ∧ rH n < 1 ∧
      rH n < w n ∧ M.a < w n ∧ w n < 1 ∧ br_cutoffPhi M (rL n) (rH n) n (w n) = 0)
    (hα0 : Tendsto (fun n => (((1 - M.F (w n)) / 2 + M.F (rL n)) / br_Ah M (w n)) ^ n)
      atTop (nhds 0)) :
    let dRH : ℕ → ℝ := fun n =>
      (n : ℝ) * br_Ah M (w n) ^ (n - 1) *
        (((1 - M.F (w n)) / 2) * duopolyJn M (rL n) n (w n) - rH n * br_Ah M (w n)) /
        (duopolyIn n (rH n) (w n) + duopolyJn M (rL n) n (w n))
    Tendsto (fun n => dRH n / (((n : ℝ) / 2) * M.f (w n) * br_Ah M (w n) ^ (n - 1)))
      atTop (nhds (-M.psi rH_lim)) ∧
    (M.psi rH_lim < 0 → ∀ᶠ n in atTop, 0 < dRH n) ∧
    (0 < M.psi rH_lim → ∀ᶠ n in atTop, dRH n < 0) := by
  intro dRH
  have hfH : 0 < M.f rH_lim := M.hf_pos rH_lim ⟨haH.le, hrH1.le⟩
  have hIJ := duopoly_IJ_limit_general M (ns := fun n => n) tendsto_id (τ := 1) haH hrH1 hw_lim
    (by filter_upwards [hdom] with n hn; exact ⟨hn.2.1, lt_trans hn.2.2.1 hn.2.2.2.2.1, hn.2.2.2.2.2.2.1⟩)
    (by simpa only [sub_self] using hα0)
  have hI_lim : Tendsto (fun n => duopolyIn n (rH n) (w n) / br_Ah M (w n)) atTop (nhds (1 / M.f rH_lim)) := by
    refine hIJ.1.congr' ?_
    filter_upwards [hdom] with n hn
    have hApos := br_Ah_pos M (le_trans M.ha0 hn.2.2.2.2.2.1.le) hn.2.2.2.2.2.2.1.le
    have hphi := hn.2.2.2.2.2.2.2; unfold br_cutoffPhi at hphi
    unfold duopolyIn
    have hrew : ∫ v in rL n..w n, (((1 - M.F (w n)) / 2 + M.F v) / br_Ah M (w n)) ^ (n - 1) =
        (∫ v in rL n..w n, ((1 - M.F (w n)) / 2 + M.F v) ^ (n - 1)) / br_Ah M (w n) ^ (n - 1) := by
      simp_rw [div_pow]; rw [intervalIntegral.integral_div]
    rw [hrew, show ∫ v in rL n..w n, ((1 - M.F (w n)) / 2 + M.F v) ^ (n - 1) =
      (w n - rH n) * br_Ah M (w n) ^ (n - 1) by linarith, mul_div_cancel_right₀ _ (pow_pos hApos _).ne']
  have hJ_lim := hIJ.2
  have hFw_lim : Tendsto (fun n => M.F (w n)) atTop (nhds (M.F rH_lim)) :=
    (M.F_continuousOn.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hw_lim
  have hfw_lim : Tendsto (fun n => M.f (w n)) atTop (nhds (M.f rH_lim)) :=
    (M.hf_cont.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hw_lim
  have hnum_lim : Tendsto (fun n => ((1 - M.F (w n)) / 2) * (duopolyJn M (rL n) n (w n) / br_Ah M (w n)) - rH n)
      atTop (nhds (((1 - M.F rH_lim) / 2) * (1 / M.f rH_lim) - rH_lim)) :=
    (((tendsto_const_nhds.sub hFw_lim).div_const 2).mul hJ_lim).sub hrH_lim
  have hden_lim : Tendsto (fun n => (duopolyIn n (rH n) (w n) / br_Ah M (w n) + duopolyJn M (rL n) n (w n) / br_Ah M (w n)) *
      (M.f (w n) / 2)) atTop (nhds ((1 / M.f rH_lim + 1 / M.f rH_lim) * (M.f rH_lim / 2))) :=
    (hI_lim.add hJ_lim).mul (hfw_lim.div_const 2)
  have hden_val : (1 / M.f rH_lim + 1 / M.f rH_lim) * (M.f rH_lim / 2) = 1 := by field_simp [hfH.ne']; ring
  rw [hden_val] at hden_lim
  have hlim : Tendsto (fun n => dRH n / (((n : ℝ) / 2) * M.f (w n) * br_Ah M (w n) ^ (n - 1)))
      atTop (nhds (-M.psi rH_lim)) := by
    have hq := hnum_lim.div hden_lim one_ne_zero
    have hpsi : (((1 - M.F rH_lim) / 2) * (1 / M.f rH_lim) - rH_lim) / 1 = -M.psi rH_lim := by
      unfold Market.psi; rw [hm]; push_cast; field_simp [hfH.ne']; ring
    rw [hpsi] at hq
    refine hq.congr' ?_
    filter_upwards [hdom] with n hn
    have hApos := br_Ah_pos M (le_trans M.ha0 hn.2.2.2.2.2.1.le) hn.2.2.2.2.2.2.1.le
    have hfw_pos := M.hf_pos (w n) ⟨hn.2.2.2.2.2.1.le, hn.2.2.2.2.2.2.1.le⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hn.1; positivity
    have hIJ_pos : 0 < duopolyIn n (rH n) (w n) + duopolyJn M (rL n) n (w n) := by
      have h1 : 0 < duopolyIn n (rH n) (w n) := by
        unfold duopolyIn; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        exact mul_pos (by linarith) (sub_pos.mpr hn.2.2.2.2.1)
      have h2 : 0 ≤ duopolyJn M (rL n) n (w n) := by
        unfold duopolyJn; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        refine mul_nonneg (by linarith) (intervalIntegral.integral_nonneg (lt_trans hn.2.2.1 hn.2.2.2.2.1).le fun v hv => ?_)
        have hF1 := (br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 hn.2.2.2.2.2.1.le, hn.2.2.2.2.2.2.1.le⟩).2
        have hFv := (br_F_mem_Icc_zero_one M ⟨le_trans hn.2.1 hv.1, le_trans hv.2 hn.2.2.2.2.2.2.1.le⟩).1
        exact pow_nonneg (div_nonneg (by linarith) hApos.le) _
      linarith
    dsimp [dRH]
    field_simp [hApos.ne', hfw_pos.ne', hn_pos.ne', hIJ_pos.ne', (pow_pos hApos (n - 1)).ne']
  refine ⟨hlim, ?_, ?_⟩
  · intro hneg
    filter_upwards [hdom, hlim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < -M.psi rH_lim))] with n hn hpos
    have hApos := br_Ah_pos M (le_trans M.ha0 hn.2.2.2.2.2.1.le) hn.2.2.2.2.2.2.1.le
    have hfw_pos := M.hf_pos (w n) ⟨hn.2.2.2.2.2.1.le, hn.2.2.2.2.2.2.1.le⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hn.1; positivity
    exact (div_pos_iff_of_pos_right (by positivity : 0 < ((n : ℝ) / 2) * M.f (w n) * br_Ah M (w n) ^ (n - 1))).mp hpos
  · intro hpos
    filter_upwards [hdom, hlim.eventually (Iio_mem_nhds (by linarith : -M.psi rH_lim < 0))] with n hn hneg
    have hApos := br_Ah_pos M (le_trans M.ha0 hn.2.2.2.2.2.1.le) hn.2.2.2.2.2.2.1.le
    have hfw_pos := M.hf_pos (w n) ⟨hn.2.2.2.2.2.1.le, hn.2.2.2.2.2.2.1.le⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := hn.1; positivity
    have hden_pos : 0 < ((n : ℝ) / 2) * M.f (w n) * br_Ah M (w n) ^ (n - 1) := by positivity
    exact (div_neg_iff.mp hneg).elim (fun h => by linarith) (fun h => h.1)

/-! #### Block 5B: Theorem S1.4 — Impossibility on Every Compact `K = [a + δ, 1] ⊂ (a, 1]` -/

/-- Symmetric pure-SPA profile `(SPA ρ, ..., SPA ρ)` is SR under `unifVisit M`. -/
private lemma duopoly_symm_spa_isSR (M : Market) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsSR M (fun _ => SPA ρ hρ0 hρ1) (unifVisit M) := by
  have heff : ∀ j k : Fin M.m, effDist M (unifVisit M) j = effDist M (unifVisit M) k := by
    intro j k; funext v; unfold effDist unifVisit; rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v _ j k _
  rw [heff j k]

/-- Equal duopoly reserves `(SPA ρ, SPA ρ)` with `0 < ρ`, `M.a ≤ ρ ≤ 1` always fail equilibrium
at EVERY finite `n ≥ 2` (by `theorem4_rho_one_all_r1` at `ρ = 1` and `theorem3_asking_price_gain`
at `ρ < 1`). -/
private lemma duopoly_eq_reserves_fails (M : Market) (_hm : M.m = 2) {n : ℕ} (_hn : 2 ≤ n)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρa : M.a ≤ ρ) (hρ1 : ρ ≤ 1) :
    let Mn := M.br_atN n
    HasProfitableDeviation Mn (duopolySPAProfile Mn ρ ρ hρ0.le hρ1 hρ0.le hρ1) := by
  intro Mn
  have hprof_sym : duopolySPAProfile Mn ρ ρ hρ0.le hρ1 hρ0.le hρ1 = fun _ => SPA ρ hρ0.le hρ1 := by
    funext j; unfold duopolySPAProfile; split_ifs <;> rfl
  have hSR_base : IsSR Mn (duopolySPAProfile Mn ρ ρ hρ0.le hρ1 hρ0.le hρ1) (unifVisit Mn) := by
    rw [hprof_sym]; exact duopoly_symm_spa_isSR Mn hρ0.le hρ1
  by_cases hρ_eq1 : ρ = 1
  · subst hρ_eq1
    have h1 := theorem4_rho_one_all_r1 Mn M.ha0 M.ha1
    have hprof_dev : (fun j => if j = seller0 Mn then SPA M.a M.ha0 M.ha1.le
        else duopolySPAProfile Mn 1 1 zero_le_one le_rfl zero_le_one le_rfl j) =
        fun j => if j = seller0 Mn then SPA M.a M.ha0 M.ha1.le else SPA 1 zero_le_one le_rfl := by
      funext j; rw [hprof_sym]
    refine ⟨seller0 Mn, SPA M.a M.ha0 M.ha1.le, unifVisit Mn, exclVisit Mn, hSR_base, ?_, ?_⟩
    · rw [hprof_dev]; exact h1.2.1
    · rw [hprof_sym, h1.1]; exact h1.2.2
  · have hρ_lt1 : ρ < 1 := lt_of_le_of_ne hρ1 hρ_eq1
    have hMn_a : Mn.a ≤ ρ := hρa
    obtain ⟨β₀, hβ₀, eOfβ, hSR_ask, _, _, _, hpos_ev⟩ := theorem3_asking_price_gain Mn hρ0 hρ_lt1 hMn_a
    have hboth : ∀ᶠ β in 𝓝[>] ρ, β ∈ Ioo ρ β₀ ∧
        ∃ (hρβ : ρ < β) (hβ1 : β ≤ 1),
          0 < sellerRev Mn (askingMech ρ β hρ0.le hρβ hβ1) (askingVisit Mn ρ (eOfβ β)) (seller0 Mn) -
            sellerRev Mn (SPA ρ hρ0.le hρ_lt1.le) (unifVisit Mn) (seller0 Mn) :=
      Filter.Eventually.and (Ioo_mem_nhdsGT hβ₀.1) hpos_ev
    obtain ⟨β, hβ_in, hρβ, hβ1, hgain⟩ := hboth.exists
    have hSR_dev : IsSR Mn (askingProfile Mn ρ β hρ0.le hβ_in.1 hβ1) (askingVisit Mn ρ (eOfβ β)) :=
      (hSR_ask β hβ_in).2.2 hβ1
    have hprof_dev : (fun j => if j = seller0 Mn then askingMech ρ β hρ0.le hρβ hβ1
        else duopolySPAProfile Mn ρ ρ hρ0.le hρ1 hρ0.le hρ1 j) =
        askingProfile Mn ρ β hρ0.le hβ_in.1 hβ1 := by
      funext j; rw [hprof_sym]; unfold askingProfile; rfl
    refine ⟨seller0 Mn, askingMech ρ β hρ0.le hρβ hβ1, unifVisit Mn, askingVisit Mn ρ (eOfβ β),
      hSR_base, ?_, ?_⟩
    · rw [hprof_dev]; exact hSR_dev
    · rw [hprof_sym]; linarith

/-- Every asymmetric duopoly `(SPA(rL), SPA(rH))` with `0 ≤ rL < rH ≤ 1` and `M.a < rH` either
immediately fails equilibrium (at `rH = 1` or corner `w = 1`) OR admits an interior cutoff
`w ∈ (rH, 1)` solving `br_cutoffPhi = 0` with an explicit uniform upper bound on `w - rH`. -/
private lemma duopoly_exists_cutoff_or_dev (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rL rH fmin : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (haH : M.a < rH) (hrH1 : rH ≤ 1)
    (hfmin : 0 < fmin) (hf_lo : ∀ v ∈ Icc M.a 1, fmin ≤ M.f v) :
    let Mn := M.br_atN n
    HasProfitableDeviation Mn (duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) hrH1) ∨
    ∃ _hrH_lt1 : rH < 1, ∃ w ∈ Ioo rH 1, br_cutoffPhi M rL rH n w = 0 ∧
      w - rH ≤ M.a * ((1 - M.F rH) / (1 + M.F rH)) ^ (n - 1) + 1 / ((n : ℝ) * fmin) ∧
      (M.a ≤ rL → w - rH ≤ 1 / ((n : ℝ) * fmin)) := by
  intro Mn
  by_cases hrH_eq1 : rH = 1
  · left; subst hrH_eq1
    apply duopoly_corner_w1_fails M hm hn hrL0 hrLH le_rfl
    unfold br_cutoffPhi; rw [M.hF_1]; simp only [sub_self, zero_div, zero_add, zero_mul, sub_zero]
    exact intervalIntegral.integral_nonneg hrLH.le fun v hv =>
      pow_nonneg (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1, hv.2⟩).1 _
  · have hrH_lt1 : rH < 1 := lt_of_le_of_ne hrH1 hrH_eq1
    by_cases hcorner : 0 ≤ br_cutoffPhi M rL rH n 1
    · exact Or.inl (duopoly_corner_w1_fails M hm hn hrL0 hrLH hrH1 hcorner)
    · push Not at hcorner
      right
      have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
      have hFH_lt1 : M.F rH < 1 := by
        rw [← M.hF_1]; exact M.F_strictMonoOn ⟨haH.le, hrH1⟩ (right_mem_Icc.mpr M.ha1.le) hrH_lt1
      have hphi_rH : 0 < br_cutoffPhi M rL rH n rH := by
        unfold br_cutoffPhi; simp only [sub_self, zero_mul, sub_zero]
        apply intervalIntegral.integral_pos hrLH
          ((continuousOn_const.add (hFc.mono (Icc_subset_Icc hrL0 hrH1))).pow (n - 1))
          (fun v hv => by
            dsimp only [Pi.pow_apply, Pi.add_apply]
            exact pow_nonneg (by linarith [hFH_lt1, (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1.le, le_trans hv.2 hrH1⟩).1]) _)
        refine ⟨(rL + rH) / 2, ⟨by linarith, by linarith⟩, by
          dsimp only [Pi.pow_apply, Pi.add_apply]
          exact pow_pos (by linarith [hFH_lt1, (br_F_mem_Icc_zero_one M (v := (rL + rH) / 2) ⟨by linarith, by linarith⟩).1]) _⟩
      have hcont := br_cutoffPhi_continuousOn M n hn hrL0 hrLH hrH_lt1
      obtain ⟨w, hw_cc, hw_zero⟩ := intermediate_value_Icc' hrH_lt1.le hcont
        ⟨hcorner.le, hphi_rH.le⟩
      have hw_oo : w ∈ Ioo rH 1 := by
        refine ⟨lt_of_le_of_ne hw_cc.1 ?_, lt_of_le_of_ne hw_cc.2 ?_⟩
        · rintro rfl; linarith
        · rintro rfl; linarith
      -- Upper bound on `w - rH` by splitting at `v_lo = max rL M.a`
      have hwa : M.a < w := lt_trans haH hw_oo.1
      have hApos : 0 < br_Ah M w := br_Ah_pos M (le_trans M.ha0 hwa.le) hw_oo.2.le
      have hA_le1 : br_Ah M w ≤ 1 := (br_Ah_bounds M (le_trans M.ha0 hwa.le) hw_oo.2.le).2
      have hbal : w - rH = ∫ v in rL..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) := by
        unfold br_cutoffPhi at hw_zero
        simp_rw [div_pow]; rw [intervalIntegral.integral_div]
        exact (eq_div_iff (pow_pos hApos _).ne').mpr (by linarith)
      obtain ⟨v_max, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr M.ha1.le) M.hf_cont
      set v_lo := max rL M.a
      have hv_rL : rL ≤ v_lo := le_max_left _ _
      have hv_a : M.a ≤ v_lo := le_max_right _ _
      have hv_w : v_lo ≤ w := max_le (lt_trans hrLH hw_oo.1).le hwa.le
      have hbd := duopoly_pow_ratio_bounds M hn hrL0 hv_rL hv_a hv_w hw_oo.2.le
        hfmin (fun v hv => hf_lo v ⟨le_trans hv_a hv.1, le_trans hv.2 hw_oo.2.le⟩)
        (fun v hv => hf_max ⟨le_trans hv_a hv.1, le_trans hv.2 hw_oo.2.le⟩)
      have hi_hi : ∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤
          1 / ((n : ℝ) * fmin) := by
        have hrat_nn : 0 ≤ ((1 - M.F w) / 2 + M.F v_lo) / br_Ah M w := div_nonneg (by
          linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2,
            (br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 hv_a, le_trans hv_w hw_oo.2.le⟩).1]) hApos.le
        have h1 : (n : ℝ) * ∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤
            br_Ah M w / fmin := by
          have h2 := hbd.2.1
          have h3 : 1 - (((1 - M.F w) / 2 + M.F v_lo) / br_Ah M w) ^ n ≤ 1 := by
            linarith [pow_nonneg hrat_nn n]
          exact le_trans h2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h3 (div_nonneg hApos.le hfmin.le))
        have h4 : (n : ℝ) * ∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤ 1 / fmin :=
          le_trans h1 (div_le_div_of_nonneg_right hA_le1 hfmin.le)
        have hnR : (0 : ℝ) < (n : ℝ) := by positivity
        rw [le_div_iff₀ (mul_pos hnR hfmin)]
        have h5 := (le_div_iff₀ hfmin).mp h4
        linarith only [h5, show (∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1)) * ((n : ℝ) * fmin) =
          (n : ℝ) * (∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1)) * fmin by ring]
      have hi_lo : ∫ v in rL..v_lo, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤
          M.a * ((1 - M.F rH) / (1 + M.F rH)) ^ (n - 1) := by
        by_cases hLa : M.a ≤ rL
        · have heq : v_lo = rL := max_eq_left hLa
          rw [heq, intervalIntegral.integral_same]
          have hFH_nn := (M.F_mem_Icc ⟨haH.le, hrH1⟩).1
          exact mul_nonneg M.ha0 (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
        · push Not at hLa
          have heq : v_lo = M.a := max_eq_right hLa.le
          rw [heq]
          have hcon : ∫ v in rL..M.a, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) =
              (M.a - rL) * ((1 - M.F w) / (1 + M.F w)) ^ (n - 1) := by
            have h1Fw : (0 : ℝ) < 1 + M.F w := by linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).1]
            rw [intervalIntegral_congr_Ioo hLa.le (g := fun _ => ((1 - M.F w) / (1 + M.F w)) ^ (n - 1)) (fun v hv => by
              rw [M.hF_below v hv.2.le]; congr 1; unfold br_Ah; field_simp [h1Fw.ne']; ring),
              intervalIntegral.integral_const, smul_eq_mul]
          rw [hcon]
          have hFw_ge : M.F rH ≤ M.F w :=
            M.F_strictMonoOn.monotoneOn ⟨haH.le, hrH1⟩ ⟨hwa.le, hw_oo.2.le⟩ hw_oo.1.le
          have hFw_le1 : M.F w ≤ 1 := (M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2
          have hFH_nn : 0 ≤ M.F rH := (M.F_mem_Icc ⟨haH.le, hrH1⟩).1
          have hrat_le : (1 - M.F w) / (1 + M.F w) ≤ (1 - M.F rH) / (1 + M.F rH) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
          have hrat_nn : 0 ≤ (1 - M.F w) / (1 + M.F w) := div_nonneg (by linarith) (by linarith)
          exact mul_le_mul (by linarith) (pow_le_pow_left₀ hrat_nn hrat_le _)
            (pow_nonneg hrat_nn _) M.ha0
      refine ⟨hrH_lt1, w, hw_oo, hw_zero, ?_, ?_⟩
      · rw [hbal, hbd.2.2]; linarith only [hi_lo, hi_hi]
      · intro hLa
        have heq : v_lo = rL := max_eq_left hLa
        rw [heq] at hi_hi
        rw [hbal, hbd.2.2, heq, intervalIntegral.integral_same, zero_add]; exact hi_hi

/-- Uniqueness of `asymW` for constant reserve sequences at a single `n ≥ 2`. -/
private lemma duopoly_asymW_eq (M : Market) {n : ℕ} (hn : 2 ≤ n) {rL rH w : ℝ}
    (hrL0 : 0 ≤ rL) (hrLH : rL < rH) (haH : M.a < rH) (hrH1 : rH < 1)
    (hw : w ∈ Ioo rH 1) (hphi : br_cutoffPhi M rL rH n w = 0) :
    asymW M (fun _ => rL) (fun _ => rH) n = w := by
  unfold asymW
  have hex : ∃ w' ∈ Ioo rH 1, br_cutoffPhi M rL rH n w' = 0 := ⟨w, hw, hphi⟩
  rw [dite_eq_left hex]
  have hanti := br_cutoffPhi_strictAntiOn M n hn hrL0 hrLH haH hrH1
  exact hanti.injOn (Ioo_subset_Icc_self hex.choose_spec.1) (Ioo_subset_Icc_self hw)
    (hex.choose_spec.2.trans hphi.symm)

/-- Existence of a single symmetric `u ∈ (0, min τ (1/2))` satisfying BOTH the feasibility
condition `(τ - u - γ) exp(-γ) < exp(-u)` AND strictly positive rescaled revenue gain
for EVERY `τ ∈ (0, 1]` and `rH > 0`. -/
private lemma duopoly_exists_tau_u (M : Market) {rH τ : ℝ} (hrH0 : 0 < rH)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ u ∈ Ioo (0 : ℝ) (min τ (1 / 2)),
      0 < u + br_gamma u ∧ u + br_gamma u < τ ∧
      (τ - u - br_gamma u) * Real.exp (-br_gamma u) < Real.exp (-u) ∧
      0 < rH * ((τ - u - br_gamma u) * Real.exp (-br_gamma u) - Real.exp (-u) + (1 - τ)) +
        (rH / τ) * ((br_gamma u + 1 - τ - u) * Real.exp (-br_gamma u) + Real.exp u - (2 - τ)) := by
  obtain ⟨C₁, hC1, C₂, hC2, htay⟩ := br_asymLimit_taylor M rH
  set K := C₁ + C₂ / τ + 1
  have hK : 1 ≤ K := by dsimp [K]; have : 0 ≤ C₂ / τ := div_nonneg hC2 hτ0.le; linarith
  have hKpos : 0 < K := by linarith
  let u := min (τ / 2) (min (1 / 4) (1 / (12 * K)))
  have hu0 : 0 < u := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hu_τ : u ≤ τ / 2 := min_le_left _ _
  have hu_4 : u ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hu_K : u ≤ 1 / (12 * K) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hu_in : u ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hu0, by linarith⟩
  have hb := br_sinh_div_bounds hu0
  have ht := htay u hu_in
  have hKu : K * u ≤ 1 / 12 := by
    have := (le_div_iff₀ (by positivity : 0 < 12 * K)).mp hu_K; linarith
  have hKu2 : K * u ^ 2 ≤ 1 / 48 := by nlinarith only [hKu, hu_4, hu0, hKpos]
  have hC1_le : C₁ ≤ K := by dsimp [K]; have : 0 ≤ C₂ / τ := div_nonneg hC2 hτ0.le; linarith
  have hC12_le : C₁ + C₂ / τ ≤ K := by dsimp [K]; linarith
  have hc1_hi : br_coeff1 u ≤ -(u ^ 2 / 6) + C₁ * u ^ 4 := by linarith [(abs_le.mp ht.1).2]
  have hc1_lo : -(u ^ 2 / 6) - C₁ * u ^ 4 ≤ br_coeff1 u := by linarith [(abs_le.mp ht.1).1]
  have hc2_lo : u ^ 2 / 3 - C₂ * u ^ 4 ≤ br_coeff2 u := by linarith [(abs_le.mp ht.2.1).1]
  have hC1_u4 : C₁ * u ^ 4 ≤ u ^ 2 / 48 := by
    have h1 : C₁ * u ^ 2 ≤ K * u ^ 2 := mul_le_mul_of_nonneg_right hC1_le (sq_nonneg u)
    nlinarith only [h1, hKu2, sq_nonneg u]
  have hC12_u4 : (C₁ + C₂ / τ) * u ^ 4 ≤ u ^ 2 / 48 := by
    have h1 : (C₁ + C₂ / τ) * u ^ 2 ≤ K * u ^ 2 := mul_le_mul_of_nonneg_right hC12_le (sq_nonneg u)
    nlinarith only [h1, hKu2, sq_nonneg u]
  have hc1_neg : br_coeff1 u < 0 := by nlinarith only [hc1_hi, hC1_u4, sq_pos_of_pos hu0]
  have hfeas : (τ - u - br_gamma u) * Real.exp (-br_gamma u) < Real.exp (-u) := by
    have h1 : (τ - u - br_gamma u) * Real.exp (-br_gamma u) - Real.exp (-u) =
        br_coeff1 u - (1 - τ) * Real.exp (-br_gamma u) := by unfold br_coeff1; ring
    have h2 : 0 ≤ (1 - τ) * Real.exp (-br_gamma u) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith only [h1, h2, hc1_neg]
  have hgain : 0 < rH * ((τ - u - br_gamma u) * Real.exp (-br_gamma u) - Real.exp (-u) + (1 - τ)) +
      (rH / τ) * ((br_gamma u + 1 - τ - u) * Real.exp (-br_gamma u) + Real.exp u - (2 - τ)) := by
    have hid : rH * ((τ - u - br_gamma u) * Real.exp (-br_gamma u) - Real.exp (-u) + (1 - τ)) +
        (rH / τ) * ((br_gamma u + 1 - τ - u) * Real.exp (-br_gamma u) + Real.exp u - (2 - τ)) =
        rH * (br_coeff1 u + br_coeff2 u / τ + ((1 - τ) ^ 2 / τ) * (Real.exp (-br_gamma u) - 1)) := by
      unfold br_coeff1 br_coeff2; field_simp [hτ0.ne']; ring
    rw [hid]
    apply mul_pos hrH0
    have hrem : 0 ≤ ((1 - τ) ^ 2 / τ) * (Real.exp (-br_gamma u) - 1) := by
      rw [hb.2.2.1]; exact mul_nonneg (div_nonneg (sq_nonneg _) hτ0.le) (by linarith [hb.1])
    have hc2_div : u ^ 2 / (3 * τ) - (C₂ / τ) * u ^ 4 ≤ br_coeff2 u / τ := by
      rw [le_div_iff₀ hτ0]
      have hmul : (u ^ 2 / (3 * τ) - (C₂ / τ) * u ^ 4) * τ = u ^ 2 / 3 - C₂ * u ^ 4 := by
        field_simp [hτ0.ne']
      rw [hmul]; exact hc2_lo
    have hτ_inv : 1 / 3 ≤ 1 / (3 * τ) := by
      rw [one_div_le_one_div (by norm_num : (0 : ℝ) < 3) (by positivity : 0 < 3 * τ)]; linarith
    have hlead : u ^ 2 / 6 ≤ u ^ 2 / (3 * τ) - u ^ 2 / 6 := by
      have h1 : u ^ 2 * (1 / 3) ≤ u ^ 2 * (1 / (3 * τ)) := mul_le_mul_of_nonneg_left hτ_inv (sq_nonneg u)
      linarith only [h1, show u ^ 2 * (1 / 3) = u ^ 2 / 3 by ring,
        show u ^ 2 * (1 / (3 * τ)) = u ^ 2 / (3 * τ) by ring]
    have hcomb : br_coeff1 u + br_coeff2 u / τ ≥ u ^ 2 / 6 - (C₁ + C₂ / τ) * u ^ 4 := by
      have hsub : -(u ^ 2 / 6) - C₁ * u ^ 4 + (u ^ 2 / (3 * τ) - (C₂ / τ) * u ^ 4) =
          (u ^ 2 / (3 * τ) - u ^ 2 / 6) - (C₁ + C₂ / τ) * u ^ 4 := by ring
      linarith only [hc1_lo, hc2_div, hlead, hsub]
    nlinarith only [hcomb, hC12_u4, hrem, sq_pos_of_pos hu0]
  exact ⟨u, ⟨hu0, lt_min (by linarith) (by linarith)⟩, by linarith [hb.2.2.2.1],
    by linarith [hb.2.2.2.2, hu_τ], hfeas, hgain⟩

/-- Subsequence version of `br_exp_pow_tendsto`: `(1 + x k / ns k)^(ns k) → exp L` and `^(ns k - 1) → exp L`. -/
private lemma duopoly_exp_pow_subseq {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {x : ℕ → ℝ} {L : ℝ} (hx : Tendsto x atTop (nhds L)) :
    Tendsto (fun k => (1 + x k / (ns k : ℝ)) ^ (ns k)) atTop (nhds (Real.exp L)) ∧
    Tendsto (fun k => (1 + x k / (ns k : ℝ)) ^ (ns k - 1)) atTop (nhds (Real.exp L)) := by
  have hmain : Tendsto (fun k => (1 + x k / (ns k : ℝ)) ^ (ns k)) atTop (nhds (Real.exp L)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hδp⟩ := Metric.continuousAt_iff.mp (Real.continuous_exp.continuousAt (x := L)) (ε / 2) (by linarith)
    have hlo_t := (Real.tendsto_one_add_div_pow_exp (L - δ / 2)).comp hns
    have hhi_t := (Real.tendsto_one_add_div_pow_exp (L + δ / 2)).comp hns
    have hx_ev : ∀ᶠ k in atTop, L - δ / 2 ≤ x k ∧ x k ≤ L + δ / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp hx (δ / 2) (by linarith)] with k hk
      rw [Real.dist_eq, abs_lt] at hk; exact ⟨by linarith, by linarith⟩
    have hpos_ev : ∀ᶠ k in atTop, 0 ≤ 1 + (L - δ / 2) / (ns k : ℝ) := by
      have h0 : Tendsto (fun k => 1 + (L - δ / 2) / (ns k : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hns))
      rw [add_zero] at h0
      filter_upwards [h0.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk using le_of_lt hk
    have hdl : |Real.exp (L - δ / 2) - Real.exp L| < ε / 2 := by
      have := hδp (by rw [Real.dist_eq, show (L - δ / 2) - L = -(δ / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
      rwa [Real.dist_eq] at this
    have hdh : |Real.exp (L + δ / 2) - Real.exp L| < ε / 2 := by
      have := hδp (by rw [Real.dist_eq, show (L + δ / 2) - L = δ / 2 by ring, abs_of_pos (by linarith)]; linarith)
      rwa [Real.dist_eq] at this
    filter_upwards [hx_ev, hpos_ev, Metric.tendsto_nhds.mp hlo_t (ε / 2) (by linarith),
      Metric.tendsto_nhds.mp hhi_t (ε / 2) (by linarith)] with k hxk hpos hlo hhi
    simp only [Function.comp_apply, Real.dist_eq] at hlo hhi ⊢
    have h1 : (1 + (L - δ / 2) / (ns k : ℝ)) ^ (ns k) ≤ (1 + x k / (ns k : ℝ)) ^ (ns k) :=
      pow_le_pow_left₀ hpos (by gcongr; exact hxk.1) _
    have h2 : (1 + x k / (ns k : ℝ)) ^ (ns k) ≤ (1 + (L + δ / 2) / (ns k : ℝ)) ^ (ns k) :=
      pow_le_pow_left₀ (le_trans hpos (by gcongr; exact hxk.1)) (by gcongr; exact hxk.2) _
    rw [abs_lt] at hlo hhi hdl hdh ⊢
    constructor <;> linarith
  refine ⟨hmain, ?_⟩
  have h1 : Tendsto (fun k => 1 + x k / (ns k : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (hx.div_atTop (tendsto_natCast_atTop_atTop.comp hns))
    simpa using h
  have hdiv := hmain.div h1 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hns.eventually (eventually_ge_atTop 1), h1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with k hk hpos
  simp only [Pi.div_apply]
  have hp : (1 + x k / (ns k : ℝ)) ^ (ns k) = (1 + x k / (ns k : ℝ)) ^ (ns k - 1) * (1 + x k / (ns k : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hp, mul_div_cancel_right₀ _ (by linarith)]

/-- Subsequence version of `br_pow_int_tendsto` for `ns : ℕ → ℕ` (`ns k → ∞`). -/
private lemma duopoly_pow_int_subseq (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {lam rH A_lim L : ℝ} (hlam : 0 < lam) (haH : M.a < rH) (hrH1 : rH < 1) (hAlim : 0 < A_lim)
    {a_seq b_seq c_seq A_seq : ℕ → ℝ}
    (ha_lim : Tendsto a_seq atTop (nhds rH)) (hb_lim : Tendsto b_seq atTop (nhds rH))
    (hA_lim : Tendsto A_seq atTop (nhds A_lim))
    (hdom : ∀ᶠ k in atTop, 0 < a_seq k ∧ a_seq k ≤ b_seq k ∧ b_seq k < 1 ∧
      0 ≤ c_seq k + lam * M.F (a_seq k))
    (hR_lim : Tendsto (fun k =>
      ((c_seq k + lam * M.F (b_seq k)) ^ (ns k) - (c_seq k + lam * M.F (a_seq k)) ^ (ns k)) / A_seq k ^ (ns k))
      atTop (nhds L)) :
    Tendsto (fun k =>
      ((ns k : ℝ) * ∫ v in a_seq k..b_seq k, (c_seq k + lam * M.F v) ^ (ns k - 1)) / A_seq k ^ (ns k))
      atTop (nhds (L / (lam * M.f rH))) := by
  have hfH : 0 < M.f rH := M.hf_pos rH ⟨haH.le, hrH1.le⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let M_L := |L| + 1
  have hML : 0 < M_L := by positivity
  let ε₁ := min (M.f rH / 2) (ε * lam * M.f rH ^ 2 / (8 * M_L))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  have hε₁2 : ε₁ ≤ M.f rH / 2 := min_le_left _ _
  have hε₁_mul : ε₁ * (8 * M_L) ≤ ε * lam * M.f rH ^ 2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.continuousWithinAt_iff.mp (M.hf_cont rH ⟨haH.le, hrH1.le⟩) ε₁ hε₁
  have hR_near := Metric.tendsto_nhds.mp hR_lim (min (1 / 2) (ε * lam * M.f rH / 4))
    (lt_min (by norm_num) (by positivity))
  filter_upwards [hns.eventually (eventually_ge_atTop 1), hdom, ha_lim.eventually (Ioi_mem_nhds haH),
    Metric.tendsto_nhds.mp ha_lim δ₁ hδ₁, Metric.tendsto_nhds.mp hb_lim δ₁ hδ₁,
    hA_lim.eventually (Ioi_mem_nhds hAlim), hR_near] with k hk hd ha_gt hab hbb hApos hRb
  set n := ns k
  set an := a_seq k; set bn := b_seq k; set cn := c_seq k; set An := A_seq k
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  have hAn_pos : 0 < An ^ n := pow_pos hApos n
  have hFc : ContinuousOn M.F (Icc an bn) := M.F_continuousOn.mono (Icc_subset_Icc ha_gt.le hd.2.2.1.le)
  have hfc : ContinuousOn M.f (Icc an bn) := M.hf_cont.mono (Icc_subset_Icc ha_gt.le hd.2.2.1.le)
  have hGk : ContinuousOn (fun v => (cn + lam * M.F v) ^ (n - 1)) (Icc an bn) :=
    (continuousOn_const.add (continuousOn_const.mul hFc)).pow (n - 1)
  have hGnn : ∀ v ∈ Icc an bn, 0 ≤ (cn + lam * M.F v) ^ (n - 1) := fun v hv => by
    have hFv : M.F an ≤ M.F v := M.F_strictMonoOn.monotoneOn ⟨ha_gt.le, le_trans hd.2.1 hd.2.2.1.le⟩
      ⟨by linarith [ha_gt, hv.1], le_trans hv.2 hd.2.2.1.le⟩ hv.1
    exact pow_nonneg (by nlinarith [hd.2.2.2]) _
  have hwin : ∀ v ∈ Icc an bn, M.f rH - ε₁ ≤ M.f v ∧ M.f v ≤ M.f rH + ε₁ := by
    intro v hv
    have hdist : dist v rH < δ₁ := by
      rw [Real.dist_eq] at hab hbb ⊢; rw [abs_lt] at hab hbb ⊢; constructor <;> linarith [hv.1, hv.2]
    have h := hfδ ⟨by linarith [ha_gt, hv.1], le_trans hv.2 hd.2.2.1.le⟩ hdist
    rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
  have hFTC : (cn + lam * M.F bn) ^ n - (cn + lam * M.F an) ^ n =
      (n : ℝ) * lam * ∫ v in an..bn, (cn + lam * M.F v) ^ (n - 1) * M.f v := by
    have hcont : ContinuousOn (fun v => (cn + lam * M.F v) ^ n) (Icc an bn) :=
      (continuousOn_const.add (continuousOn_const.mul hFc)).pow n
    have hderiv : ∀ v ∈ Ioo an bn, HasDerivAt (fun t => (cn + lam * M.F t) ^ n)
        ((n : ℝ) * lam * ((cn + lam * M.F v) ^ (n - 1) * M.f v)) v := by
      intro v hv
      have h1 := ((M.hF_deriv_open v ⟨lt_trans ha_gt hv.1, lt_trans hv.2 hd.2.2.1⟩).const_mul lam).const_add cn
      have h2 := h1.pow n
      convert h2 using 1; ring
    have hint : IntervalIntegrable (fun v => (n : ℝ) * lam * ((cn + lam * M.F v) ^ (n - 1) * M.f v)) volume an bn :=
      ((continuousOn_const.mul (hGk.mul hfc)).mono (by rw [uIcc_of_le hd.2.1])).intervalIntegrable
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hd.2.1 hcont hderiv hint).symm
  have hiG : IntervalIntegrable (fun v => (cn + lam * M.F v) ^ (n - 1)) volume an bn :=
    (hGk.mono (by rw [uIcc_of_le hd.2.1])).intervalIntegrable
  have hiGf : IntervalIntegrable (fun v => (cn + lam * M.F v) ^ (n - 1) * M.f v) volume an bn :=
    ((hGk.mul hfc).mono (by rw [uIcc_of_le hd.2.1])).intervalIntegrable
  have hlo := intervalIntegral.integral_mono_on hd.2.1 (hiG.const_mul (M.f rH - ε₁)) hiGf (fun v hv => by
    rw [mul_comm (M.f rH - ε₁)]; exact mul_le_mul_of_nonneg_left (hwin v hv).1 (hGnn v hv))
  have hhi := intervalIntegral.integral_mono_on hd.2.1 hiGf (hiG.const_mul (M.f rH + ε₁)) (fun v hv => by
    rw [mul_comm (M.f rH + ε₁)]; exact mul_le_mul_of_nonneg_left (hwin v hv).2 (hGnn v hv))
  rw [intervalIntegral.integral_const_mul] at hlo hhi
  set R := ((cn + lam * M.F bn) ^ n - (cn + lam * M.F an) ^ n) / An ^ n
  set I := ((n : ℝ) * ∫ v in an..bn, (cn + lam * M.F v) ^ (n - 1)) / An ^ n
  have hfe : 0 < M.f rH - ε₁ := by linarith [hε₁2]
  have hfe_hi : 0 < M.f rH + ε₁ := by linarith [hε₁]
  have hI_le : I ≤ R / (lam * (M.f rH - ε₁)) := by
    rw [le_div_iff₀ (mul_pos hlam hfe)]; dsimp [I, R]; rw [hFTC]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hAn_pos]
    have hmul := mul_le_mul_of_nonneg_left hlo (mul_pos hnR hlam).le
    linarith only [hmul,
      show (n : ℝ) * (∫ v in an..bn, (cn + lam * M.F v) ^ (n - 1)) * (lam * (M.f rH - ε₁)) =
        (n : ℝ) * lam * ((M.f rH - ε₁) * ∫ v in an..bn, (cn + lam * M.F v) ^ (n - 1)) by ring]
  have hI_ge : R / (lam * (M.f rH + ε₁)) ≤ I := by
    rw [div_le_iff₀ (mul_pos hlam hfe_hi)]; dsimp [I, R]; rw [hFTC]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hAn_pos]
    have hmul := mul_le_mul_of_nonneg_left hhi (mul_pos hnR hlam).le
    linarith only [hmul,
      show (n : ℝ) * (∫ v in an..bn, (cn + lam * M.F v) ^ (n - 1)) * (lam * (M.f rH + ε₁)) =
        (n : ℝ) * lam * ((M.f rH + ε₁) * ∫ v in an..bn, (cn + lam * M.F v) ^ (n - 1)) by ring]
  have hI_nn : 0 ≤ I := div_nonneg (mul_nonneg hnR.le (intervalIntegral.integral_nonneg hd.2.1 hGnn)) hAn_pos.le
  have hR_nn : 0 ≤ R := by linarith [mul_nonneg (mul_pos hlam hfe).le hI_nn, (le_div_iff₀ (mul_pos hlam hfe)).mp hI_le]
  rw [Real.dist_eq] at hRb ⊢
  have hR1 : |R - L| < 1 / 2 := lt_of_lt_of_le hRb (min_le_left _ _)
  have hR2 : |R - L| < ε * lam * M.f rH / 4 := lt_of_lt_of_le hRb (min_le_right _ _)
  have hR_le_ML : R ≤ M_L := by have := (abs_lt.mp hR1).2; have := le_abs_self L; dsimp [M_L]; linarith
  have he1 : R / (lam * (M.f rH - ε₁)) - R / (lam * M.f rH) ≤ ε / 2 := by
    rw [div_sub_div _ _ (mul_pos hlam hfe).ne' (mul_pos hlam hfH).ne',
      div_le_iff₀ (mul_pos (mul_pos hlam hfe) (mul_pos hlam hfH))]
    have hnum : R * (lam * M.f rH) - lam * (M.f rH - ε₁) * R = lam * R * ε₁ := by ring
    rw [hnum]
    have h1 : lam * R * ε₁ ≤ lam * M_L * ε₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le_ML hlam.le) hε₁.le
    have h2 : M.f rH ^ 2 / 2 ≤ (M.f rH - ε₁) * M.f rH := by nlinarith only [hε₁2, hfH]
    have h2' : lam ^ 2 * (M.f rH ^ 2 / 2) ≤ (lam * (M.f rH - ε₁)) * (lam * M.f rH) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg lam)
      linarith only [this, show lam ^ 2 * ((M.f rH - ε₁) * M.f rH) = (lam * (M.f rH - ε₁)) * (lam * M.f rH) by ring]
    have h2'' : (ε / 2) * (lam ^ 2 * (M.f rH ^ 2 / 2)) ≤ (ε / 2) * ((lam * (M.f rH - ε₁)) * (lam * M.f rH)) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    have h3 : lam * (ε₁ * (8 * M_L)) ≤ lam * (ε * lam * M.f rH ^ 2) := mul_le_mul_of_nonneg_left hε₁_mul hlam.le
    have hnn : (0 : ℝ) ≤ (ε / 2) * (lam ^ 2 * (M.f rH ^ 2 / 2)) := by positivity
    linarith only [h1, h2'', h3, hnn,
      show lam * (ε₁ * (8 * M_L)) = 8 * (lam * M_L * ε₁) by ring,
      show lam * (ε * lam * M.f rH ^ 2) = 4 * ((ε / 2) * (lam ^ 2 * (M.f rH ^ 2 / 2))) by ring]
  have he2 : R / (lam * M.f rH) - R / (lam * (M.f rH + ε₁)) ≤ ε / 2 := by
    rw [div_sub_div _ _ (mul_pos hlam hfH).ne' (mul_pos hlam hfe_hi).ne',
      div_le_iff₀ (mul_pos (mul_pos hlam hfH) (mul_pos hlam hfe_hi))]
    have hnum : R * (lam * (M.f rH + ε₁)) - lam * M.f rH * R = lam * R * ε₁ := by ring
    rw [hnum]
    have h1 : lam * R * ε₁ ≤ lam * M_L * ε₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_le_ML hlam.le) hε₁.le
    have h2 : M.f rH ^ 2 ≤ M.f rH * (M.f rH + ε₁) := by nlinarith only [hε₁, hfH]
    have h2' : lam ^ 2 * M.f rH ^ 2 ≤ (lam * M.f rH) * (lam * (M.f rH + ε₁)) := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg lam)
      linarith only [this, show lam ^ 2 * (M.f rH * (M.f rH + ε₁)) = (lam * M.f rH) * (lam * (M.f rH + ε₁)) by ring]
    have h2'' : (ε / 2) * (lam ^ 2 * M.f rH ^ 2) ≤ (ε / 2) * ((lam * M.f rH) * (lam * (M.f rH + ε₁))) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    have h3 : lam * (ε₁ * (8 * M_L)) ≤ lam * (ε * lam * M.f rH ^ 2) := mul_le_mul_of_nonneg_left hε₁_mul hlam.le
    have hnn : (0 : ℝ) ≤ (ε / 2) * (lam ^ 2 * M.f rH ^ 2) := by positivity
    linarith only [h1, h2'', h3, hnn,
      show lam * (ε₁ * (8 * M_L)) = 8 * (lam * M_L * ε₁) by ring,
      show lam * (ε * lam * M.f rH ^ 2) = 2 * ((ε / 2) * (lam ^ 2 * M.f rH ^ 2)) by ring]
  have hRL : |R / (lam * M.f rH) - L / (lam * M.f rH)| < ε / 4 := by
    rw [← sub_div, abs_div, abs_of_pos (mul_pos hlam hfH), div_lt_iff₀ (mul_pos hlam hfH)]; linarith only [hR2]
  rw [abs_lt] at hRL ⊢
  constructor <;> linarith only [hI_le, hI_ge, he1, he2, hRL.1, hRL.2, hε]

/-- Subsequence `γ_k → br_gamma u` and ordering `0 < qa < q0 < That < 1/2` along any subsequence
`ns k → ∞` with `w k → rH_lim ∈ (M.a, 1)`. -/
private lemma duopoly_tau_gammaN_tendsto (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL rH w : ℕ → ℝ} {rH_lim u : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1) (hu : 0 < u)
    (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL k ∧ rL k < rH k ∧ rH k < 1 ∧
      M.a < rH k ∧ w k ∈ Ioo (rH k) 1 ∧ br_cutoffPhi M (rL k) (rH k) (ns k) (w k) = 0) :
    let qa : ℕ → ℝ := fun k => asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let q0 : ℕ → ℝ := fun k => asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let That : ℕ → ℝ := fun k => asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let barx : ℕ → ℝ := fun k => asymBarX M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let γN : ℕ → ℝ := fun k => asymGammaN M (fun _ => rL k) (fun _ => rH k) u (ns k)
    (∀ᶠ k in atTop,
      0 < qa k ∧ qa k < q0 k ∧ q0 k < That k ∧ That k < 1 / 2 ∧
      (1 - q0 k) ^ (ns k - 1) = barx k ∧ |γN k| < u) ∧
    Tendsto γN atTop (nhds (br_gamma u)) := by
  intro qa q0 That barx γN
  have hW_ev : ∀ᶠ k in atTop, asymW M (fun _ => rL k) (fun _ => rH k) (ns k) = w k := by
    filter_upwards [hdom] with k hk
    exact duopoly_asymW_eq M hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2
  have hFH_pos : 0 < M.F rH_lim := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨haH.le, hrH1.le⟩ haH
  have hFH_lt1 : M.F rH_lim < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨haH.le, hrH1.le⟩ (right_mem_Icc.mpr M.ha1.le) hrH1
  have hF_lim : Tendsto (fun k => M.F (w k)) atTop (nhds (M.F rH_lim)) :=
    (M.F_continuousOn.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hw_lim
  have hqw_lim : Tendsto (fun k => asymQw M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    refine ((tendsto_const_nhds.sub hF_lim).div_const 2).congr' ?_
    filter_upwards [hW_ev] with k hk; unfold asymQw; rw [hk]
  have hAn_lim : Tendsto (fun k => asymAn M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds (1 - (1 - M.F rH_lim) / 2)) := tendsto_const_nhds.sub hqw_lim
  have hδ_lim : Tendsto (fun k => asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k)) atTop (nhds 0) :=
    hAn_lim.div_atTop (tendsto_natCast_atTop_atTop.comp hns)
  have hqa_lim : Tendsto qa atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    dsimp only [qa]; unfold asymQa; have h := hqw_lim.sub (hδ_lim.const_mul u); simpa using h
  have hThat_lim : Tendsto That atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    dsimp only [That]; unfold asymThat; have h := hqw_lim.add (hδ_lim.const_mul u); simpa using h
  have hord : ∀ᶠ k in atTop,
      0 < qa k ∧ qa k < q0 k ∧ q0 k < That k ∧ That k < 1 / 2 ∧
      (1 - q0 k) ^ (ns k - 1) = barx k ∧ |γN k| < u := by
    filter_upwards [hdom, hqa_lim.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < (1 - M.F rH_lim) / 2)),
      hThat_lim.eventually (Iio_mem_nhds (by linarith : (1 - M.F rH_lim) / 2 < 1 / 2)),
      hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hqa0 hThat5 hAn5
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    have h2n : (2 : ℝ) ≤ (ns k : ℝ) := by exact_mod_cast hk.1
    have hn1R : (0 : ℝ) < (ns k : ℝ) - 1 := by linarith
    have hδpos : 0 < asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k) := div_pos (by linarith) hnR
    have hqa_lt_That : qa k < That k := by dsimp [qa, That]; unfold asymQa asymThat; linarith [mul_pos hu hδpos]
    have h1T_pos : 0 < 1 - That k := by linarith
    have hpb := poolAvg_strict_bounds hk.1 h1T_pos.le (by linarith : 1 - That k < 1 - qa k)
    have hbarx_pos : 0 < barx k := lt_trans (pow_pos h1T_pos _) hpb.1
    have hpow_eq : (1 - q0 k) ^ (ns k - 1) = barx k := by
      dsimp [q0, barx]; unfold asymQ0
      rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul hbarx_pos.le]
      have hcast : ((ns k - 1 : ℕ) : ℝ) = (ns k : ℝ) - 1 := by rw [Nat.cast_sub (by have := hk.1; omega), Nat.cast_one]
      rw [hcast, one_div_mul_cancel hn1R.ne', Real.rpow_one]
    have h1q0_pos : 0 < 1 - q0 k := by dsimp [q0]; unfold asymQ0; rw [sub_sub_cancel]; exact Real.rpow_pos_of_pos hbarx_pos _
    have hlt1 : 1 - That k < 1 - q0 k := by
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ h1q0_pos.le hle (ns k - 1)
      rw [hpow_eq] at this; dsimp only [barx] at this; unfold asymBarX at this; linarith [hpb.1]
    have hlt2 : 1 - q0 k < 1 - qa k := by
      by_contra hle; push Not at hle
      have := pow_le_pow_left₀ (by linarith) hle (ns k - 1)
      rw [hpow_eq] at this; dsimp only [barx] at this; unfold asymBarX at this; linarith [hpb.2]
    have hγ_abs : |γN k| < u := by
      dsimp [γN]; unfold asymGammaN; rw [abs_div, abs_of_pos hδpos, div_lt_iff₀ hδpos, abs_lt]
      dsimp [That] at hlt1; dsimp [qa] at hlt2; unfold asymThat at hlt1; unfold asymQa at hlt2
      constructor <;> linarith
    exact ⟨hqa0, by linarith, by linarith, hThat5, hpow_eq, hγ_abs⟩
  refine ⟨hord, ?_⟩
  have hratio_lim : Tendsto (fun k => barx k / asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k - 1))
      atTop (nhds (Real.exp (-br_gamma u))) := by
    have hsub := (((Real.tendsto_one_add_div_pow_exp u).comp hns).sub
      ((Real.tendsto_one_add_div_pow_exp (-u)).comp hns)).div_const (2 * u)
    have hval : (Real.exp u - Real.exp (-u)) / (2 * u) = Real.exp (-br_gamma u) := by
      rw [(br_sinh_div_bounds hu).2.2.1, Real.sinh_eq]; ring
    rw [hval] at hsub
    refine hsub.congr' ?_
    filter_upwards [hdom, hord, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk ho hAn5
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hne : 1 - asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k) ≠
        1 - asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k) := by linarith [ho.2.1, ho.2.2.1]
    dsimp [barx]; unfold asymBarX poolAvg
    rw [ite_eq_right hne]
    have h1a : 1 - qa k = asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) * (1 + u / (ns k : ℝ)) := by
      dsimp [qa]; unfold asymQa asymDelta asymAn; field_simp [hnR.ne']; ring
    have h1T : 1 - That k = asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) * (1 + -u / (ns k : ℝ)) := by
      dsimp [That]; unfold asymThat asymDelta asymAn; field_simp [hnR.ne']; ring
    have hdiff : (1 - qa k) - (1 - That k) = 2 * u * asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) / (ns k : ℝ) := by
      dsimp [qa, That]; unfold asymQa asymThat asymDelta; ring
    rw [hdiff, h1a, h1T, mul_pow, mul_pow]
    have hpow : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k) =
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k - 1) * asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by have := hk.1; omega)]
    rw [hpow]; field_simp [hnR.ne', hAn_pos.ne', hu.ne']
  have hlog_lim : Tendsto (fun k => ((ns k : ℝ) - 1) * Real.log (1 - γN k / (ns k : ℝ)))
      atTop (nhds (-br_gamma u)) := by
    have h := (Real.continuousAt_log (Real.exp_pos _).ne').tendsto.comp hratio_lim
    rw [Real.log_exp] at h
    refine h.congr' ?_
    filter_upwards [hdom, hord, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk ho hAn5
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    have h1q : (1 - q0 k) / asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) = 1 - γN k / (ns k : ℝ) := by
      have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
          1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
      dsimp [q0, γN]; unfold asymGammaN asymDelta; field_simp [hAn_pos.ne', hnR.ne']; rw [hAn_def]; ring
    simp only [Function.comp_apply]
    rw [← ho.2.2.2.2.1, ← div_pow, h1q, Real.log_pow, Nat.cast_sub (by have := hk.1; omega), Nat.cast_one]
  have hrem0 : Tendsto (fun k => (((ns k : ℝ) - 1) / (ns k : ℝ)) * γN k +
      ((ns k : ℝ) - 1) * Real.log (1 - γN k / (ns k : ℝ))) atTop (nhds 0) := by
    have hbound : Tendsto (fun k => 2 * u ^ 2 / (ns k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hns)
    rw [Metric.tendsto_nhds]; intro ε hε
    have hsmall : ∀ᶠ k in atTop, u / (ns k : ℝ) ≤ 1 / 2 :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hns)).eventually
        (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hdom, hord, hsmall, Metric.tendsto_nhds.mp hbound ε hε] with k hk ho hs hbn
    rw [Real.dist_eq, sub_zero] at hbn ⊢
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    have h2n : (2 : ℝ) ≤ (ns k : ℝ) := by exact_mod_cast hk.1
    have hn1R : (0 : ℝ) < (ns k : ℝ) - 1 := by linarith
    have hx_le : |γN k / (ns k : ℝ)| ≤ u / (ns k : ℝ) := by
      rw [abs_div, abs_of_pos hnR]; exact div_le_div_of_nonneg_right ho.2.2.2.2.2.le hnR.le
    have hx_lt1 : |γN k / (ns k : ℝ)| < 1 := by linarith
    have hlb := Real.abs_log_sub_add_sum_range_le hx_lt1 1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at hlb
    have hstep : |γN k / (ns k : ℝ) + Real.log (1 - γN k / (ns k : ℝ))| ≤ 2 * (u / (ns k : ℝ)) ^ 2 := by
      have h1 : |γN k / (ns k : ℝ) + Real.log (1 - γN k / (ns k : ℝ))| ≤
          |γN k / (ns k : ℝ)| ^ 2 / (1 - |γN k / (ns k : ℝ)|) := hlb
      have hden : (1 / 2 : ℝ) ≤ 1 - |γN k / (ns k : ℝ)| := by linarith
      have hsq : |γN k / (ns k : ℝ)| ^ 2 ≤ (u / (ns k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hx_le 2
      have h2 : |γN k / (ns k : ℝ)| ^ 2 / (1 - |γN k / (ns k : ℝ)|) ≤ (u / (ns k : ℝ)) ^ 2 / (1 / 2) :=
        div_le_div₀ (sq_nonneg _) hsq (by norm_num) hden
      linarith
    have hfac : (((ns k : ℝ) - 1) / (ns k : ℝ)) * γN k + ((ns k : ℝ) - 1) * Real.log (1 - γN k / (ns k : ℝ)) =
        ((ns k : ℝ) - 1) * (γN k / (ns k : ℝ) + Real.log (1 - γN k / (ns k : ℝ))) := by ring
    rw [hfac, abs_mul, abs_of_pos hn1R]
    have h3 : ((ns k : ℝ) - 1) * |γN k / (ns k : ℝ) + Real.log (1 - γN k / (ns k : ℝ))| ≤
        (ns k : ℝ) * (2 * (u / (ns k : ℝ)) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hstep hn1R.le
      nlinarith only [this, hnR, hn1R, sq_nonneg (u / (ns k : ℝ))]
    have h4 : (ns k : ℝ) * (2 * (u / (ns k : ℝ)) ^ 2) = 2 * u ^ 2 / (ns k : ℝ) := by field_simp [hnR.ne']
    rw [abs_of_pos (by positivity : 0 < 2 * u ^ 2 / (ns k : ℝ))] at hbn
    linarith
  have hfrac : Tendsto (fun k => (((ns k : ℝ) - 1) / (ns k : ℝ)) * γN k) atTop (nhds (br_gamma u)) := by
    have h := hrem0.sub hlog_lim
    rw [zero_sub, neg_neg] at h
    exact h.congr (fun k => by ring)
  have hrat : Tendsto (fun k => ((ns k : ℝ) - 1) / (ns k : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp hns))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hns.eventually (eventually_ge_atTop 1)] with k hk
    have hnR : (0 : ℝ) < (ns k : ℝ) := by positivity
    simp only [Function.comp_apply]; field_simp [hnR.ne']
  have hdiv := hfrac.div hrat one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hdom] with k hk
  have hn1 : ((ns k : ℝ) - 1) / (ns k : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (ns k : ℝ) := by exact_mod_cast hk.1
    exact div_ne_zero (by linarith) (by positivity)
  simp only [Pi.div_apply]; exact mul_div_cancel_left₀ _ hn1

/-- Subsequence `v_0` existence, `v_0 ∈ (M.a, rH k)`, `v_0 → rH_lim`, and eq. (21) power limit
`((1 - That)^n - (q0 + F v0)^n) / A^n → (τ - u - γ) * exp(-γ)`. -/
private lemma duopoly_tau_v0 (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL rH w : ℕ → ℝ} {rH_lim τ u : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1)
    (_hτ0 : 0 < τ) (_hτ1 : τ ≤ 1) (hu : 0 < u) (_huγ_pos : 0 < u + br_gamma u)
    (huγ_lt : u + br_gamma u < τ)
    (hfeas : (τ - u - br_gamma u) * Real.exp (-br_gamma u) < Real.exp (-u))
    (hrH_lim : Tendsto rH atTop (nhds rH_lim)) (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL k ∧ rL k < rH k ∧ rH k < 1 ∧
      M.a < rH k ∧ w k ∈ Ioo (rH k) 1 ∧ br_cutoffPhi M (rL k) (rH k) (ns k) (w k) = 0)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) :
    let v0 : ℕ → ℝ := fun k => asymV0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let vh : ℕ → ℝ := fun k => asymVhat M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let q0 : ℕ → ℝ := fun k => asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let That : ℕ → ℝ := fun k => asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let An : ℕ → ℝ := fun k => asymAn M (fun _ => rL k) (fun _ => rH k) (ns k)
    let δn : ℕ → ℝ := fun k => asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k)
    (∀ᶠ k in atTop, M.a < v0 k ∧ v0 k < rH k ∧ rH k < vh k ∧ vh k < w k ∧
      M.F (vh k) = 1 - (That k + q0 k) ∧
      ∫ v in v0 k..vh k, (q0 k + M.F v) ^ (ns k - 1) = (vh k - rH k) * (1 - q0 k) ^ (ns k - 1)) ∧
    Tendsto v0 atTop (nhds rH_lim) ∧ Tendsto vh atTop (nhds rH_lim) ∧
    Tendsto (fun k => (w k - rH k) / δn k) atTop (nhds (τ / M.f rH_lim)) ∧
    Tendsto (fun k => ((1 - That k) ^ (ns k) - (q0 k + M.F (v0 k)) ^ (ns k)) / An k ^ (ns k))
      atTop (nhds ((τ - u - br_gamma u) * Real.exp (-br_gamma u))) := by
  intro v0 vh q0 That An δn
  have hfH : 0 < M.f rH_lim := M.hf_pos rH_lim ⟨haH.le, hrH1.le⟩
  have hFH_pos : 0 < M.F rH_lim := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨haH.le, hrH1.le⟩ haH
  have hFH_lt1 : M.F rH_lim < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨haH.le, hrH1.le⟩ (right_mem_Icc.mpr M.ha1.le) hrH1
  have hW_ev : ∀ᶠ k in atTop, asymW M (fun _ => rL k) (fun _ => rH k) (ns k) = w k := by
    filter_upwards [hdom] with k hk
    exact duopoly_asymW_eq M hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2
  have hγ := duopoly_tau_gammaN_tendsto M hns haH hrH1 hu hw_lim hdom
  have hF_w : Tendsto (fun k => M.F (w k)) atTop (nhds (M.F rH_lim)) :=
    (M.F_continuousOn.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hw_lim
  have hqw_lim : Tendsto (fun k => asymQw M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    refine ((tendsto_const_nhds.sub hF_w).div_const 2).congr' ?_
    filter_upwards [hW_ev] with k hk; unfold asymQw; rw [hk]
  have hAn_lim : Tendsto An atTop (nhds (1 - (1 - M.F rH_lim) / 2)) := tendsto_const_nhds.sub hqw_lim
  have hδ_lim : Tendsto δn atTop (nhds 0) := hAn_lim.div_atTop (tendsto_natCast_atTop_atTop.comp hns)
  have hThat_lim : Tendsto That atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    dsimp only [That]; unfold asymThat; have h := hqw_lim.add (hδ_lim.const_mul u); simpa using h
  have hq0_lim : Tendsto q0 atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    have h := hqw_lim.add (hγ.2.mul hδ_lim); rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hdom, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hAn5
    have hδpos : 0 < asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k) := div_pos (by linarith) (by have := hk.1; positivity)
    dsimp only [q0, δn]; unfold asymGammaN; field_simp [hδpos.ne']; ring
  -- `(w k - rH k) / δn k → τ / f(rH_lim)` from `duopoly_IJ_limit_step` (`d = 0`)
  have hwr_lim : Tendsto (fun k => (w k - rH k) / δn k) atTop (nhds (τ / M.f rH_lim)) := by
    have hstep := duopoly_IJ_limit_step M hns haH hrH1 hw_lim
      (by filter_upwards [hdom] with k hk; exact ⟨hk.2.1, lt_trans hk.2.2.1 hk.2.2.2.2.2.1.1, hk.2.2.2.2.2.1.2⟩)
      hα_lim 0 (by omega)
    refine hstep.congr' ?_
    filter_upwards [hdom, hW_ev] with k hk hwk
    have hApos := br_Ah_pos M (le_trans M.ha0 (lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le) hk.2.2.2.2.2.1.2.le
    have hAn_eq : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) = br_Ah M (w k) := by
      unfold asymAn asymQw br_Ah; rw [hwk]; ring
    have hphi := hk.2.2.2.2.2.2; unfold br_cutoffPhi at hphi
    have hint : ∫ v in rL k..w k, (((1 - M.F (w k)) / 2 + M.F v) / br_Ah M (w k)) ^ (ns k - 1) = w k - rH k := by
      simp_rw [div_pow]; rw [intervalIntegral.integral_div]
      exact (div_eq_iff (pow_pos hApos _).ne').mpr (by linarith)
    simp only [Nat.sub_zero]; rw [hint]; dsimp only [δn]; unfold asymDelta; rw [hAn_eq]
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    field_simp [hApos.ne', hnR.ne']
  -- `vh → rH_lim`, `M.F (vh k) = 1 - (That k + q0 k)`, `(vh k - rH k) / δn k → (τ - u - γ) / f(rH_lim)`
  have h1Tq_lim : Tendsto (fun k => 1 - (That k + q0 k)) atTop (nhds (M.F rH_lim)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hThat_lim.add hq0_lim)
    convert h using 2; ring
  have hFvh_ev : ∀ᶠ k in atTop, M.F (vh k) = 1 - (That k + q0 k) ∧ vh k ∈ Ioo M.a (w k) := by
    filter_upwards [hdom, hW_ev, hγ.1,
      h1Tq_lim.eventually (Ioo_mem_nhds hFH_pos hFH_lt1),
      hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hwk hγk hmem hAn5
    have hδpos : 0 < δn k := div_pos (by linarith) (by have := hk.1; positivity)
    have hFvh : M.F (vh k) = 1 - (That k + q0 k) := M.F_invF hmem.1.le hmem.2.le
    have hvh_mem : vh k ∈ Icc M.a 1 := M.invF_mem hmem.1.le hmem.2.le
    have hvh_a : M.a < vh k := by
      by_contra hle; push Not at hle
      have : M.F (vh k) = 0 := M.hF_below _ hle; linarith [hmem.1]
    have hvh_w : vh k < w k := by
      have hFw : M.F (w k) = 1 - 2 * asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := by
        unfold asymQw; rw [hwk]; ring
      have hlt : M.F (vh k) < M.F (w k) := by
        rw [hFvh, hFw]
        have hq0_lt : asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k) < q0 k := hγk.2.1
        dsimp only [That, q0] at hq0_lt ⊢
        unfold asymQa at hq0_lt
        unfold asymThat
        linarith
      by_contra hle; push Not at hle
      have := M.F_strictMonoOn.monotoneOn ⟨lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1 |>.le, hk.2.2.2.2.2.1.2.le⟩
        hvh_mem hle; linarith
    exact ⟨hFvh, hvh_a, hvh_w⟩
  have hvh_lim : Tendsto vh atTop (nhds rH_lim) := by
    have hcont : ContinuousAt M.invF (M.F rH_lim) :=
      M.invF_continuousOn.continuousAt (Icc_mem_nhds hFH_pos hFH_lt1)
    have h := hcont.tendsto.comp h1Tq_lim
    rw [M.invF_F ⟨haH.le, hrH1.le⟩] at h; exact h
  have hwvh_lim : Tendsto (fun k => (w k - vh k) / δn k) atTop (nhds ((u + br_gamma u) / M.f rH_lim)) := by
    refine br_F_gap_tendsto M haH hrH1 hvh_lim hw_lim ?_ ?_
    · filter_upwards [hdom, hFvh_ev, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
        with k hk hvhk hAn5
      exact ⟨lt_of_le_of_lt M.ha0 hvhk.2.1, hvhk.2.2.le, hk.2.2.2.2.2.1.2,
        div_pos (by linarith) (by have := hk.1; positivity)⟩
    · refine ((tendsto_const_nhds (x := u)).add hγ.2).congr' ?_
      filter_upwards [hdom, hW_ev, hFvh_ev,
        hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
        with k hk hwk hvhk hAn5
      have hδpos : 0 < asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k) := div_pos (by linarith) (by have := hk.1; positivity)
      have hFw : M.F (w k) = 1 - 2 * asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := by
        unfold asymQw; rw [hwk]; ring
      rw [hFw, hvhk.1]; dsimp only [That, q0, δn]; unfold asymThat asymGammaN; field_simp [hδpos.ne']; ring
  have hvhr_lim : Tendsto (fun k => (vh k - rH k) / δn k) atTop (nhds ((τ - u - br_gamma u) / M.f rH_lim)) := by
    have h := hwr_lim.sub hwvh_lim
    rw [show τ / M.f rH_lim - (u + br_gamma u) / M.f rH_lim = (τ - u - br_gamma u) / M.f rH_lim by ring] at h
    exact h.congr (fun k => by ring)
  -- Power ratios for `(1 - That)^n / A^n → exp(-u)` and `(1 - q0)^(n-1) / A^(n-1) → exp(-γ)`
  have h1T_pow : Tendsto (fun k => (1 - That k) ^ (ns k) / An k ^ (ns k)) atTop (nhds (Real.exp (-u))) := by
    refine ((Real.tendsto_one_add_div_pow_exp (-u)).comp hns).congr' ?_
    filter_upwards [hdom, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
        1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
    simp only [Function.comp_apply]; rw [← div_pow]; congr 1
    dsimp only [That, An]; unfold asymThat asymDelta; field_simp [hnR, hAn_pos.ne']; rw [hAn_def]; ring
  have h1q0_pow : Tendsto (fun k => (1 - q0 k) ^ (ns k - 1) / An k ^ (ns k - 1))
      atTop (nhds (Real.exp (-br_gamma u))) := by
    refine (duopoly_exp_pow_subseq hns hγ.2.neg).2.congr' ?_
    filter_upwards [hdom, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
        1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
    rw [← div_pow]; congr 1
    dsimp only [q0, An]; unfold asymGammaN asymDelta; field_simp [hnR, hAn_pos.ne']; rw [hAn_def]; ring
  have hrhs_lim : Tendsto (fun k => ((ns k : ℝ) * ((vh k - rH k) * (1 - q0 k) ^ (ns k - 1))) / An k ^ (ns k))
      atTop (nhds (((τ - u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u))) := by
    refine (hvhr_lim.mul h1q0_pow).congr' ?_
    filter_upwards [hdom, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hpow : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k) =
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k - 1) * asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by have := hk.1; omega)]
    dsimp only [δn, An]; unfold asymDelta; rw [hpow]; field_simp [hnR, hAn_pos.ne']
  -- Helper: for EVERY `δ > 0` with `M.a < rH_lim - δ`, eventually `v0 k ∈ (rH_lim - δ, rH k)` & solves eq. (20)!
  have hv0_gt : ∀ δ > 0, M.a < rH_lim - δ →
      ∀ᶠ k in atTop, rH_lim - δ < v0 k ∧ v0 k < rH k ∧ rH k < vh k ∧
        ∫ v in v0 k..vh k, (q0 k + M.F v) ^ (ns k - 1) = (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) := by
    intro δ hδ hδ_a
    set gap := Real.exp (-u) - (τ - u - br_gamma u) * Real.exp (-br_gamma u)
    have hgap : 0 < gap := sub_pos.mpr hfeas
    set ηf := min (M.f rH_lim / 2) (gap * M.f rH_lim / (4 * Real.exp (-u)))
    have hηf : 0 < ηf := lt_min (by positivity) (by positivity)
    obtain ⟨δf, hδf, hfc⟩ := Metric.continuousWithinAt_iff.mp (M.hf_cont rH_lim ⟨haH.le, hrH1.le⟩) ηf hηf
    set δ₁ := min δ (min (δf / 2) ((1 - rH_lim) / 2))
    have hδ₁ : 0 < δ₁ := lt_min hδ (lt_min (by positivity) (by linarith))
    have hδ₁_a : M.a < rH_lim - δ₁ := by linarith [min_le_left δ (min (δf / 2) ((1 - rH_lim) / 2))]
    set vlo := rH_lim - δ₁
    have hFvlo_lt : M.F vlo < M.F rH_lim :=
      M.F_strictMonoOn ⟨hδ₁_a.le, by linarith⟩ ⟨haH.le, hrH1.le⟩ (by dsimp [vlo]; linarith)
    have hrat_vlo_lim : Tendsto (fun k => (q0 k + M.F vlo) / An k) atTop
        (nhds (((1 - M.F rH_lim) / 2 + M.F vlo) / (1 - (1 - M.F rH_lim) / 2))) :=
      (hq0_lim.add tendsto_const_nhds).div hAn_lim (by linarith)
    have hrat_vlo_lt1 : ((1 - M.F rH_lim) / 2 + M.F vlo) / (1 - (1 - M.F rH_lim) / 2) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    set ρv := (((1 - M.F rH_lim) / 2 + M.F vlo) / (1 - (1 - M.F rH_lim) / 2) + 1) / 2
    have hρv_lt1 : ρv < 1 := by dsimp [ρv]; linarith
    have hρv_nn : 0 ≤ ρv := by
      have h1 := (M.F_mem_Icc ⟨hδ₁_a.le, by linarith⟩).1
      have : 0 ≤ ((1 - M.F rH_lim) / 2 + M.F vlo) / (1 - (1 - M.F rH_lim) / 2) := div_nonneg (by linarith) (by linarith)
      dsimp [ρv]; linarith
    have hvlo_pow0 : Tendsto (fun k => ((q0 k + M.F vlo) / An k) ^ (ns k)) atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρv_nn hρv_lt1).comp hns) ?_ ?_
      · filter_upwards [hγ.1, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
          with k hγk hAn5
        exact pow_nonneg (div_nonneg (by linarith [hγk.1, hγk.2.1, (M.F_mem_Icc ⟨hδ₁_a.le, by linarith⟩).1]) (by linarith)) _
      · filter_upwards [hγ.1, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2)),
          hrat_vlo_lim.eventually (Iio_mem_nhds (by dsimp only [ρv]; linarith [hrat_vlo_lt1] :
            ((1 - M.F rH_lim) / 2 + M.F vlo) / (1 - (1 - M.F rH_lim) / 2) < ρv))] with k hγk hAn5 hlt
        exact pow_le_pow_left₀ (div_nonneg (by linarith [hγk.1, hγk.2.1, (M.F_mem_Icc ⟨hδ₁_a.le, by linarith⟩).1]) (by linarith)) hlt.le _
    -- Compare `(exp(-u) / (f(rH_lim) + ηf))` vs `((τ - u - γ) * exp(-γ) / f(rH_lim))`
    have hstrict_lim : ((τ - u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u) <
        Real.exp (-u) / (M.f rH_lim + ηf) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : ηf ≤ gap * M.f rH_lim / (4 * Real.exp (-u)) := min_le_right _ _
      have h2 : ηf * Real.exp (-u) ≤ gap * M.f rH_lim / 4 := by
        have := (le_div_iff₀ (by positivity : 0 < 4 * Real.exp (-u))).mp h1; linarith
      have h3 : ((τ - u - br_gamma u) * Real.exp (-br_gamma u)) * (M.f rH_lim + ηf) ≤
          ((τ - u - br_gamma u) * Real.exp (-br_gamma u)) * M.f rH_lim + Real.exp (-u) * ηf := by
        nlinarith only [hfeas, hηf]
      have h4 : ((τ - u - br_gamma u) * Real.exp (-br_gamma u)) * M.f rH_lim + gap * M.f rH_lim / 4 <
          Real.exp (-u) * M.f rH_lim := by dsimp [gap]; nlinarith only [hgap, hfH]
      have h5 : ((τ - u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u) * (M.f rH_lim + ηf) =
          (((τ - u - br_gamma u) * Real.exp (-br_gamma u)) * (M.f rH_lim + ηf)) / M.f rH_lim := by ring
      rw [h5, div_lt_iff₀ hfH]; linarith only [h2, h3, h4]
    set mid := (((τ - u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u) + Real.exp (-u) / (M.f rH_lim + ηf)) / 2
    have hlb_lim : Tendsto (fun k => (1 / (M.f rH_lim + ηf)) *
        ((1 - That k) ^ (ns k) / An k ^ (ns k) - ((q0 k + M.F vlo) / An k) ^ (ns k)))
        atTop (nhds (Real.exp (-u) / (M.f rH_lim + ηf))) := by
      have h := (h1T_pow.sub hvlo_pow0).const_mul (1 / (M.f rH_lim + ηf))
      rw [sub_zero, one_div_mul_eq_div] at h; exact h
    filter_upwards [hdom, hγ.1, hFvh_ev,
      hrH_lim.eventually (Ioi_mem_nhds (by dsimp [vlo]; linarith : vlo < rH_lim)),
      hvhr_lim.eventually (Ioi_mem_nhds (div_pos (by linarith [huγ_lt] : 0 < τ - u - br_gamma u) hfH)),
      hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2)),
      Metric.tendsto_nhds.mp hvh_lim (δf / 2) (by positivity),
      hrhs_lim.eventually (Iio_mem_nhds (show ((τ - u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u) < mid by dsimp only [mid]; linarith [hstrict_lim])),
      hlb_lim.eventually (Ioi_mem_nhds (show mid < Real.exp (-u) / (M.f rH_lim + ηf) by dsimp only [mid]; linarith [hstrict_lim]))]
      with k hk hγk hvhk hrH_gt hvhr_pos hAn5 hvh_near hrhs_lt hlb_gt
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    have hAn_pos : 0 < An k := by linarith
    have hδpos : 0 < δn k := div_pos hAn_pos hnR
    have hrH_lt_vh : rH k < vh k := by
      have := (div_pos_iff_of_pos_right hδpos).mp hvhr_pos; linarith
    have hvlo_lt_vh : vlo < vh k := lt_trans hrH_gt hrH_lt_vh
    have hvh_lt1 : vh k < 1 := lt_trans hvhk.2.2 hk.2.2.2.2.2.1.2
    -- FTC lower bound on `∫_{vlo}^{vh k} (q0 k + M.F v)^(ns k - 1)`
    have hFTC_lb : (1 / (M.f rH_lim + ηf)) * ((1 - That k) ^ (ns k) - (q0 k + M.F vlo) ^ (ns k)) ≤
        (ns k : ℝ) * ∫ v in vlo..vh k, (q0 k + M.F v) ^ (ns k - 1) := by
      have hFc : ContinuousOn M.F (Icc vlo (vh k)) := M.F_continuousOn.mono (Icc_subset_Icc hδ₁_a.le hvh_lt1.le)
      have hf_cont_loc : ContinuousOn M.f (Icc vlo (vh k)) := M.hf_cont.mono (Icc_subset_Icc hδ₁_a.le hvh_lt1.le)
      have hGk : ContinuousOn (fun v => (q0 k + M.F v) ^ (ns k - 1)) (Icc vlo (vh k)) :=
        (continuousOn_const.add hFc).pow _
      have hFTC : (1 - That k) ^ (ns k) - (q0 k + M.F vlo) ^ (ns k) =
          (ns k : ℝ) * ∫ v in vlo..vh k, (q0 k + M.F v) ^ (ns k - 1) * M.f v := by
        have hFvh_add : q0 k + M.F (vh k) = 1 - That k := by rw [hvhk.1]; ring
        rw [← hFvh_add, ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hvlo_lt_vh.le
          ((continuousOn_const.add hFc).pow _) (fun v hv => ?_)
          (((continuousOn_const.mul (hGk.mul hf_cont_loc)).mono (by rw [uIcc_of_le hvlo_lt_vh.le])).intervalIntegrable)).symm
        have h1 := (M.hF_deriv_open v ⟨lt_trans hδ₁_a hv.1, lt_trans hv.2 hvh_lt1⟩).const_add (q0 k)
        exact (h1.fun_pow (ns k)).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
      have hhi : ∫ v in vlo..vh k, (q0 k + M.F v) ^ (ns k - 1) * M.f v ≤
          (M.f rH_lim + ηf) * ∫ v in vlo..vh k, (q0 k + M.F v) ^ (ns k - 1) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hvlo_lt_vh.le
          (((hGk.mul hf_cont_loc).mono (by rw [uIcc_of_le hvlo_lt_vh.le])).intervalIntegrable)
          (((hGk.mono (by rw [uIcc_of_le hvlo_lt_vh.le])).intervalIntegrable).const_mul _) fun v hv => ?_
        rw [mul_comm (M.f rH_lim + ηf)]
        have hdist : dist v rH_lim < δf := by
          rw [Real.dist_eq] at hvh_near ⊢; rw [abs_lt] at hvh_near ⊢
          have h1 : δ₁ ≤ δf / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
          constructor <;> linarith [hv.1, hv.2]
        have hf_ub := hfc ⟨le_trans hδ₁_a.le hv.1, le_trans hv.2 hvh_lt1.le⟩ hdist
        rw [Real.dist_eq, abs_lt] at hf_ub
        have hFv_nn : 0 ≤ M.F v := (M.F_mem_Icc ⟨le_trans hδ₁_a.le hv.1, le_trans hv.2 hvh_lt1.le⟩).1
        exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith [hγk.1, hγk.2.1]) _)
      rw [hFTC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith only [hhi, hnR]
    have hstrict_vlo : (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) <
        ∫ v in vlo..vh k, (q0 k + M.F v) ^ (ns k - 1) := by
      have hAnp : 0 < An k ^ (ns k) := pow_pos hAn_pos _
      have h1 : (ns k : ℝ) * ((vh k - rH k) * (1 - q0 k) ^ (ns k - 1)) < mid * An k ^ (ns k) :=
        (div_lt_iff₀ hAnp).mp hrhs_lt
      have h2 : mid * An k ^ (ns k) < (1 / (M.f rH_lim + ηf)) * ((1 - That k) ^ (ns k) - (q0 k + M.F vlo) ^ (ns k)) := by
        have hrew : (1 / (M.f rH_lim + ηf)) * ((1 - That k) ^ (ns k) / An k ^ (ns k) - ((q0 k + M.F vlo) / An k) ^ (ns k)) =
            ((1 / (M.f rH_lim + ηf)) * ((1 - That k) ^ (ns k) - (q0 k + M.F vlo) ^ (ns k))) / An k ^ (ns k) := by
          rw [div_pow]; ring
        rw [hrew, lt_div_iff₀ hAnp] at hlb_gt; exact hlb_gt
      nlinarith only [h1, h2, hFTC_lb, hnR]
    -- Strictly decreasing continuous function `G(x) = ∫_x^{vh k} (q0 k + M.F v)^(ns k - 1)` on `[M.a, vh k]`
    have hGc : ContinuousOn (fun v => (q0 k + M.F v) ^ (ns k - 1)) (Icc M.a (vh k)) :=
      (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc le_rfl hvh_lt1.le))).pow _
    have hG_anti : StrictAntiOn (fun x => ∫ v in x..vh k, (q0 k + M.F v) ^ (ns k - 1)) (Icc M.a (vh k)) := by
      intro x₁ hx₁ x₂ hx₂ h12
      have hi1 : IntervalIntegrable (fun v => (q0 k + M.F v) ^ (ns k - 1)) volume x₁ x₂ :=
        (hGc.mono (by rw [uIcc_of_le h12.le]; exact Icc_subset_Icc hx₁.1 hx₂.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun v => (q0 k + M.F v) ^ (ns k - 1)) volume x₂ (vh k) :=
        (hGc.mono (by rw [uIcc_of_le hx₂.2]; exact Icc_subset_Icc hx₂.1 le_rfl)).intervalIntegrable
      have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hq0_pos : 0 < q0 k := lt_trans hγk.1 hγk.2.1
      have hpos : 0 < ∫ v in x₁..x₂, (q0 k + M.F v) ^ (ns k - 1) := by
        apply intervalIntegral.integral_pos h12 (hGc.mono (Icc_subset_Icc hx₁.1 hx₂.2))
          (fun v hv => pow_nonneg (by
            linarith [hq0_pos, (M.F_mem_Icc ⟨le_trans hx₁.1 hv.1.le, le_trans hv.2 (le_trans hx₂.2 hvh_lt1.le)⟩).1]) _)
        refine ⟨(x₁ + x₂) / 2, ⟨by linarith, by linarith⟩, pow_pos (by
          linarith [hq0_pos, (M.F_mem_Icc (v := (x₁ + x₂) / 2) ⟨by linarith [hx₁.1, h12], by linarith [hx₂.2, hvh_lt1, h12]⟩).1]) _⟩
      linarith
    have hG_cont : ContinuousOn (fun x => ∫ v in x..vh k, (q0 k + M.F v) ^ (ns k - 1)) (Icc vlo (vh k)) := by
      have h1 : ContinuousOn (fun x => (∫ v in M.a..vh k, (q0 k + M.F v) ^ (ns k - 1)) -
          ∫ v in M.a..x, (q0 k + M.F v) ^ (ns k - 1)) (Icc M.a (vh k)) :=
        continuousOn_const.sub (continuousOn_primitive_Icc hvhk.2.1.le hGc)
      refine (h1.mono (Icc_subset_Icc hδ₁_a.le le_rfl)).congr fun x hx => ?_
      have hi1 : IntervalIntegrable (fun v => (q0 k + M.F v) ^ (ns k - 1)) volume M.a x :=
        (hGc.mono (by rw [uIcc_of_le (le_trans hδ₁_a.le hx.1)]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun v => (q0 k + M.F v) ^ (ns k - 1)) volume x (vh k) :=
        (hGc.mono (by rw [uIcc_of_le hx.2]; exact Icc_subset_Icc (le_trans hδ₁_a.le hx.1) le_rfl)).intervalIntegrable
      dsimp only [Pi.sub_apply]
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hrhs_pos : 0 < (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) :=
      mul_pos (sub_pos.mpr hrH_lt_vh) (pow_pos (by linarith [hγk.2.2.1, hγk.2.2.2.1]) _)
    have hG_at_vh : (∫ v in vh k..vh k, (q0 k + M.F v) ^ (ns k - 1)) = 0 := intervalIntegral.integral_same
    obtain ⟨x0, hx0_cc, hx0_eq⟩ := intermediate_value_Icc' hvlo_lt_vh.le hG_cont
      ⟨by linarith, hstrict_vlo.le⟩
    have hx0_oo : x0 ∈ Ioo vlo (vh k) := by
      refine ⟨lt_of_le_of_ne hx0_cc.1 ?_, lt_of_le_of_ne hx0_cc.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    have hex : ∃ v0' ∈ Ioo M.a (vh k),
        ∫ v in v0'..vh k, (q0 k + M.F v) ^ (ns k - 1) = (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) :=
      ⟨x0, ⟨lt_trans hδ₁_a hx0_oo.1, hx0_oo.2⟩, hx0_eq⟩
    have hv0_eq : v0 k = x0 := by
      dsimp [v0]; unfold asymV0; rw [dite_eq_left hex]
      exact hG_anti.injOn (Ioo_subset_Icc_self hex.choose_spec.1)
        ⟨(lt_trans hδ₁_a hx0_oo.1).le, hx0_oo.2.le⟩ (hex.choose_spec.2.trans hx0_eq.symm)
    -- Also `x0 < rH k` because `G(rH k) < (vh k - rH k) * (1 - q0 k)^(ns k - 1) = G(x0)`!
    have hx0_lt_rH : x0 < rH k := by
      have hG_rH : ∫ v in rH k..vh k, (q0 k + M.F v) ^ (ns k - 1) <
          (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) := by
        have hsub : 0 < ∫ v in rH k..vh k, ((1 - q0 k) ^ (ns k - 1) - (q0 k + M.F v) ^ (ns k - 1)) := by
          have hq0_pos : 0 < q0 k := lt_trans hγk.1 hγk.2.1
          apply intervalIntegral.integral_pos hrH_lt_vh
            (continuousOn_const.sub (hGc.mono (Icc_subset_Icc hk.2.2.2.2.1.le le_rfl)))
          · intro v hv
            have hFv : M.F v ≤ M.F (vh k) := M.F_strictMonoOn.monotoneOn
              ⟨le_trans hk.2.2.2.2.1.le hv.1.le, le_trans hv.2 hvh_lt1.le⟩ ⟨hvhk.2.1.le, hvh_lt1.le⟩ hv.2
            have hle : q0 k + M.F v ≤ 1 - q0 k := by
              have hvh1 : M.F (vh k) = 1 - (That k + q0 k) := hvhk.1
              have hqt : q0 k < That k := hγk.2.2.1
              linarith only [hFv, hvh1, hqt]
            simp only [Pi.sub_apply]
            have hnn : 0 ≤ q0 k + M.F v := by
              linarith [hq0_pos, (M.F_mem_Icc ⟨le_trans hk.2.2.2.2.1.le hv.1.le, le_trans hv.2 hvh_lt1.le⟩).1]
            linarith [pow_le_pow_left₀ hnn hle (ns k - 1)]
          · refine ⟨(rH k + vh k) / 2, ⟨by linarith, by linarith⟩, ?_⟩
            have hFv : M.F ((rH k + vh k) / 2) ≤ M.F (vh k) := M.F_strictMonoOn.monotoneOn
              ⟨by linarith [hk.2.2.2.2.1, hrH_lt_vh], by linarith [hvh_lt1, hrH_lt_vh]⟩
              ⟨hvhk.2.1.le, hvh_lt1.le⟩ (by linarith)
            have hlt : q0 k + M.F ((rH k + vh k) / 2) < 1 - q0 k := by
              have hvh1 : M.F (vh k) = 1 - (That k + q0 k) := hvhk.1
              have hqt : q0 k < That k := hγk.2.2.1
              linarith only [hFv, hvh1, hqt]
            have hnn : 0 ≤ q0 k + M.F ((rH k + vh k) / 2) := by
              linarith [hq0_pos, (M.F_mem_Icc (v := (rH k + vh k) / 2) ⟨by linarith [hk.2.2.2.2.1, hrH_lt_vh], by linarith [hvh_lt1, hrH_lt_vh]⟩).1]
            simp only [Pi.sub_apply]
            linarith [pow_lt_pow_left₀ hlt hnn (by have := hk.1; omega : ns k - 1 ≠ 0)]
        rw [intervalIntegral.integral_sub intervalIntegrable_const
          ((hGc.mono (by rw [uIcc_of_le hrH_lt_vh.le]; exact Icc_subset_Icc hk.2.2.2.2.1.le le_rfl)).intervalIntegrable),
          intervalIntegral.integral_const, smul_eq_mul] at hsub
        linarith
      by_contra hle; push Not at hle
      have hge := hG_anti.antitoneOn ⟨hk.2.2.2.2.1.le, hrH_lt_vh.le⟩
        ⟨(lt_trans hδ₁_a hx0_oo.1).le, hx0_oo.2.le⟩ hle
      linarith
    have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
    have hx0_gt : rH_lim - δ₁ < x0 := hx0_oo.1
    rw [hv0_eq]
    exact ⟨by linarith [hδ₁_le, hx0_gt], hx0_lt_rH, hrH_lt_vh, hx0_eq⟩
  -- Deduce `v0 → rH_lim`, `v0 ∈ (M.a, rH k)`, and eq. (21) power limit!
  have hv0_base := hv0_gt ((rH_lim - M.a) / 2) (by linarith) (by linarith)
  have hv0_ev : ∀ᶠ k in atTop, M.a < v0 k ∧ v0 k < rH k ∧ rH k < vh k ∧ vh k < w k ∧
      M.F (vh k) = 1 - (That k + q0 k) ∧
      ∫ v in v0 k..vh k, (q0 k + M.F v) ^ (ns k - 1) = (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) := by
    filter_upwards [hv0_base, hFvh_ev] with k h1 h2
    exact ⟨by linarith [h1.1, haH], h1.2.1, h1.2.2.1, h2.2.2, h2.1, h1.2.2.2⟩
  have hv0_lim : Tendsto v0 atTop (nhds rH_lim) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set δ := min ε ((rH_lim - M.a) / 2)
    have hδ : 0 < δ := lt_min hε (by linarith)
    filter_upwards [hv0_gt δ hδ (by linarith [min_le_right ε ((rH_lim - M.a) / 2)]),
      Metric.tendsto_nhds.mp hrH_lim ε hε] with k h1 h2
    rw [Real.dist_eq, abs_lt] at h2 ⊢
    exact ⟨by linarith [h1.1, min_le_left ε ((rH_lim - M.a) / 2)], by linarith [h1.2.1, h2.2]⟩
  have heq21 : Tendsto (fun k => ((1 - That k) ^ (ns k) - (q0 k + M.F (v0 k)) ^ (ns k)) / An k ^ (ns k))
      atTop (nhds ((τ - u - br_gamma u) * Real.exp (-br_gamma u))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    set L0 := ((τ - u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u)
    set M_L := |L0| + 1
    set ε₁ := min (M.f rH_lim / 2) (ε / (4 * M_L))
    have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
    obtain ⟨δ₁, hδ₁, hfδ⟩ := Metric.continuousWithinAt_iff.mp (M.hf_cont rH_lim ⟨haH.le, hrH1.le⟩) ε₁ hε₁
    filter_upwards [hdom, hγ.1, hv0_ev,
      Metric.tendsto_nhds.mp hv0_lim δ₁ hδ₁, Metric.tendsto_nhds.mp hvh_lim δ₁ hδ₁,
      hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2)),
      Metric.tendsto_nhds.mp hrhs_lim (min (1 / 2) (ε / (4 * M.f rH_lim)))
        (lt_min (by norm_num) (by positivity))] with k hk hγk hv0k hv0d hvhd hAn5 hrhsd
    have hnR : (0 : ℝ) < (ns k : ℝ) := by have := hk.1; positivity
    have hAn_pos : 0 < An k := by linarith
    have hAnp : 0 < An k ^ (ns k) := pow_pos hAn_pos _
    have hv0_lt_vh : v0 k < vh k := lt_trans hv0k.2.1 hv0k.2.2.1
    have hvh_lt1 : vh k < 1 := lt_trans hv0k.2.2.2.1 hk.2.2.2.2.2.1.2
    have hFc : ContinuousOn M.F (Icc (v0 k) (vh k)) := M.F_continuousOn.mono (Icc_subset_Icc hv0k.1.le hvh_lt1.le)
    have hfc : ContinuousOn M.f (Icc (v0 k) (vh k)) := M.hf_cont.mono (Icc_subset_Icc hv0k.1.le hvh_lt1.le)
    have hGk : ContinuousOn (fun v => (q0 k + M.F v) ^ (ns k - 1)) (Icc (v0 k) (vh k)) :=
      (continuousOn_const.add hFc).pow _
    have hFTC : (1 - That k) ^ (ns k) - (q0 k + M.F (v0 k)) ^ (ns k) =
        (ns k : ℝ) * ∫ v in v0 k..vh k, (q0 k + M.F v) ^ (ns k - 1) * M.f v := by
      have hFvh_add : q0 k + M.F (vh k) = 1 - That k := by rw [hv0k.2.2.2.2.1]; ring
      rw [← hFvh_add, ← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv0_lt_vh.le
        ((continuousOn_const.add hFc).pow _) (fun v hv => ?_)
        (((continuousOn_const.mul (hGk.mul hfc)).mono (by rw [uIcc_of_le hv0_lt_vh.le])).intervalIntegrable)).symm
      have h1 := (M.hF_deriv_open v ⟨lt_trans hv0k.1 hv.1, lt_trans hv.2 hvh_lt1⟩).const_add (q0 k)
      exact (h1.fun_pow (ns k)).congr_deriv (by dsimp only [Pi.mul_apply]; ring)
    have hwin : ∀ v ∈ Icc (v0 k) (vh k), M.f rH_lim - ε₁ ≤ M.f v ∧ M.f v ≤ M.f rH_lim + ε₁ := by
      intro v hv
      have hdist : dist v rH_lim < δ₁ := by
        rw [Real.dist_eq] at hv0d hvhd ⊢; rw [abs_lt] at hv0d hvhd ⊢; constructor <;> linarith [hv.1, hv.2]
      have h := hfδ ⟨le_trans hv0k.1.le hv.1, le_trans hv.2 hvh_lt1.le⟩ hdist
      rw [Real.dist_eq, abs_lt] at h; exact ⟨by linarith, by linarith⟩
    have hiG : IntervalIntegrable (fun v => (q0 k + M.F v) ^ (ns k - 1)) volume (v0 k) (vh k) :=
      (hGk.mono (by rw [uIcc_of_le hv0_lt_vh.le])).intervalIntegrable
    have hiGf : IntervalIntegrable (fun v => (q0 k + M.F v) ^ (ns k - 1) * M.f v) volume (v0 k) (vh k) :=
      ((hGk.mul hfc).mono (by rw [uIcc_of_le hv0_lt_vh.le])).intervalIntegrable
    have hGnn : ∀ v ∈ Icc (v0 k) (vh k), 0 ≤ (q0 k + M.F v) ^ (ns k - 1) := fun v hv =>
      pow_nonneg (by linarith [hγk.1, hγk.2.1, (M.F_mem_Icc ⟨le_trans hv0k.1.le hv.1, le_trans hv.2 hvh_lt1.le⟩).1]) _
    have hlo := intervalIntegral.integral_mono_on hv0_lt_vh.le (hiG.const_mul (M.f rH_lim - ε₁)) hiGf
      (fun v hv => by rw [mul_comm (M.f rH_lim - ε₁)]; exact mul_le_mul_of_nonneg_left (hwin v hv).1 (hGnn v hv))
    have hhi := intervalIntegral.integral_mono_on hv0_lt_vh.le hiGf (hiG.const_mul (M.f rH_lim + ε₁))
      (fun v hv => by rw [mul_comm (M.f rH_lim + ε₁)]; exact mul_le_mul_of_nonneg_left (hwin v hv).2 (hGnn v hv))
    rw [intervalIntegral.integral_const_mul, hv0k.2.2.2.2.2] at hlo hhi
    set S := ((ns k : ℝ) * ((vh k - rH k) * (1 - q0 k) ^ (ns k - 1))) / An k ^ (ns k)
    set R := ((1 - That k) ^ (ns k) - (q0 k + M.F (v0 k)) ^ (ns k)) / An k ^ (ns k)
    have hR_lo : (M.f rH_lim - ε₁) * S ≤ R := by
      dsimp [S, R]; rw [hFTC, mul_div_assoc', div_le_div_iff_of_pos_right hAnp]; nlinarith only [hlo, hnR]
    have hR_hi : R ≤ (M.f rH_lim + ε₁) * S := by
      dsimp [S, R]; rw [hFTC, mul_div_assoc', div_le_div_iff_of_pos_right hAnp]; nlinarith only [hhi, hnR]
    have hS_nn : 0 ≤ S := div_nonneg (mul_nonneg hnR.le (mul_nonneg (sub_nonneg.mpr hv0k.2.2.1.le)
      (pow_nonneg (by linarith [hγk.2.2.1, hγk.2.2.2.1]) _))) hAnp.le
    rw [Real.dist_eq] at hrhsd ⊢
    have hS1 : |S - L0| < 1 / 2 := lt_of_lt_of_le hrhsd (min_le_left _ _)
    have hS2 : |S - L0| < ε / (4 * M.f rH_lim) := lt_of_lt_of_le hrhsd (min_le_right _ _)
    have hS_le : S ≤ M_L := by have := (abs_lt.mp hS1).2; have := le_abs_self L0; dsimp [M_L]; linarith
    have hε1S : ε₁ * S ≤ ε / 4 := by
      have h1 : ε₁ * S ≤ ε₁ * M_L := mul_le_mul_of_nonneg_left hS_le hε₁.le
      have h2 : ε₁ ≤ ε / (4 * M_L) := min_le_right _ _
      have h3 : ε₁ * (4 * M_L) ≤ ε := (le_div_iff₀ (by positivity)).mp h2
      linarith only [h1, h3]
    have hfSL : |M.f rH_lim * S - (τ - u - br_gamma u) * Real.exp (-br_gamma u)| < ε / 4 := by
      have heq : M.f rH_lim * S - (τ - u - br_gamma u) * Real.exp (-br_gamma u) = M.f rH_lim * (S - L0) := by
        dsimp [L0]; field_simp [hfH.ne']
      rw [heq, abs_mul, abs_of_pos hfH]
      have := (lt_div_iff₀ (by positivity : 0 < 4 * M.f rH_lim)).mp hS2; linarith only [this]
    rw [abs_lt] at hfSL ⊢
    constructor <;> nlinarith only [hR_lo, hR_hi, hε1S, hfSL.1, hfSL.2, hε]
  exact ⟨hv0_ev, hv0_lim, hvh_lim, hwr_lim, heq21⟩

/-- Full deviation coordinate ordering and limits along a subsequence `ns k → ∞`. -/
private lemma duopoly_tau_coords (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL rH w : ℕ → ℝ} {rH_lim τ u : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hu : 0 < u) (huγ_pos : 0 < u + br_gamma u)
    (huγ_lt : u + br_gamma u < τ)
    (hfeas : (τ - u - br_gamma u) * Real.exp (-br_gamma u) < Real.exp (-u))
    (hrH_lim : Tendsto rH atTop (nhds rH_lim)) (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL k ∧ rL k < rH k ∧ rH k < 1 ∧
      M.a < rH k ∧ w k ∈ Ioo (rH k) 1 ∧ br_cutoffPhi M (rL k) (rH k) (ns k) (w k) = 0)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) :
    let v0 : ℕ → ℝ := fun k => asymV0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let vh : ℕ → ℝ := fun k => asymVhat M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let v2 : ℕ → ℝ := fun k => asymV2 M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let β : ℕ → ℝ := fun k => asymBeta M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let va : ℕ → ℝ := fun k => asymVa M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let qa : ℕ → ℝ := fun k => asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let q0 : ℕ → ℝ := fun k => asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let That : ℕ → ℝ := fun k => asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let barx : ℕ → ℝ := fun k => asymBarX M (fun _ => rL k) (fun _ => rH k) u (ns k)
    let δn : ℕ → ℝ := fun k => asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k)
    (∀ᶠ k in atTop, M.a < v0 k ∧ v0 k < rH k ∧ rH k < vh k ∧ vh k < w k ∧
      w k < v2 k ∧ v2 k < β k ∧ β k < va k ∧ va k < 1 ∧
      M.F (va k) = 1 - 2 * qa k ∧ M.F (v2 k) = 1 - (qa k + q0 k) ∧ M.F (vh k) = 1 - (That k + q0 k) ∧
      ∫ v in v0 k..vh k, (q0 k + M.F v) ^ (ns k - 1) = (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) ∧
      (β k - rH k) * barx k + (va k - β k) * (1 - qa k) ^ (ns k - 1) =
        (v2 k - rH k) * barx k + ∫ t in v2 k..va k, (qa k + M.F t) ^ (ns k - 1)) ∧
    Tendsto v2 atTop (nhds rH_lim) ∧ Tendsto va atTop (nhds rH_lim) ∧
    Tendsto (fun k => (v2 k - rH k) / δn k) atTop (nhds ((τ + u - br_gamma u) / M.f rH_lim)) := by
  intro v0 vh v2 β va qa q0 That barx δn
  have hfH : 0 < M.f rH_lim := M.hf_pos rH_lim ⟨haH.le, hrH1.le⟩
  have hFH_pos : 0 < M.F rH_lim := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨haH.le, hrH1.le⟩ haH
  have hFH_lt1 : M.F rH_lim < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨haH.le, hrH1.le⟩ (right_mem_Icc.mpr M.ha1.le) hrH1
  have hW_ev : ∀ᶠ k in atTop, asymW M (fun _ => rL k) (fun _ => rH k) (ns k) = w k := by
    filter_upwards [hdom] with k hk
    exact duopoly_asymW_eq M hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2
  have hγ := duopoly_tau_gammaN_tendsto M hns haH hrH1 hu hw_lim hdom
  have hv0 := duopoly_tau_v0 M hns haH hrH1 hτ0 hτ1 hu huγ_pos huγ_lt hfeas hrH_lim hw_lim hdom hα_lim
  have hF_w : Tendsto (fun k => M.F (w k)) atTop (nhds (M.F rH_lim)) :=
    (M.F_continuousOn.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hw_lim
  have hqw_lim : Tendsto (fun k => asymQw M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    refine ((tendsto_const_nhds.sub hF_w).div_const 2).congr' ?_
    filter_upwards [hW_ev] with k hk; unfold asymQw; rw [hk]
  have hAn_lim : Tendsto (fun k => asymAn M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds (1 - (1 - M.F rH_lim) / 2)) := tendsto_const_nhds.sub hqw_lim
  have hδ_lim : Tendsto δn atTop (nhds 0) := hAn_lim.div_atTop (tendsto_natCast_atTop_atTop.comp hns)
  have hqa_lim : Tendsto qa atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    dsimp only [qa]; unfold asymQa; have h := hqw_lim.sub (hδ_lim.const_mul u); simpa using h
  have hq0_lim : Tendsto q0 atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    have h := hqw_lim.add (hγ.2.mul hδ_lim); rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hdom, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hAn5
    have hδpos : 0 < asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k) := div_pos (by linarith) (by have := hk.1; positivity)
    dsimp only [q0, δn]; unfold asymGammaN; field_simp [hδpos.ne']; ring
  have h12qa_lim : Tendsto (fun k => 1 - 2 * qa k) atTop (nhds (M.F rH_lim)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hqa_lim.const_mul 2); convert h using 2; ring
  have h1qaq0_lim : Tendsto (fun k => 1 - (qa k + q0 k)) atTop (nhds (M.F rH_lim)) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hqa_lim.add hq0_lim); convert h using 2; ring
  have hinv_c : ContinuousAt M.invF (M.F rH_lim) := M.invF_continuousOn.continuousAt (Icc_mem_nhds hFH_pos hFH_lt1)
  have hva_lim : Tendsto va atTop (nhds rH_lim) := by
    have h := hinv_c.tendsto.comp h12qa_lim; rwa [M.invF_F ⟨haH.le, hrH1.le⟩] at h
  have hv2_lim : Tendsto v2 atTop (nhds rH_lim) := by
    have h := hinv_c.tendsto.comp h1qaq0_lim; rwa [M.invF_F ⟨haH.le, hrH1.le⟩] at h
  have hcoords_ev : ∀ᶠ k in atTop, M.a < v0 k ∧ v0 k < rH k ∧ rH k < vh k ∧ vh k < w k ∧
      w k < v2 k ∧ v2 k < β k ∧ β k < va k ∧ va k < 1 ∧
      M.F (va k) = 1 - 2 * qa k ∧ M.F (v2 k) = 1 - (qa k + q0 k) ∧ M.F (vh k) = 1 - (That k + q0 k) ∧
      ∫ v in v0 k..vh k, (q0 k + M.F v) ^ (ns k - 1) = (vh k - rH k) * (1 - q0 k) ^ (ns k - 1) ∧
      (β k - rH k) * barx k + (va k - β k) * (1 - qa k) ^ (ns k - 1) =
        (v2 k - rH k) * barx k + ∫ t in v2 k..va k, (qa k + M.F t) ^ (ns k - 1) := by
    filter_upwards [hdom, hW_ev, hγ.1, hv0.1,
      h12qa_lim.eventually (Ioo_mem_nhds hFH_pos hFH_lt1),
      h1qaq0_lim.eventually (Ioo_mem_nhds hFH_pos hFH_lt1),
      hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
      with k hk hwk hγk hv0k hmem_a hmem_2 hAn5
    have hδpos : 0 < δn k := div_pos (by linarith) (by have := hk.1; positivity)
    have hFva : M.F (va k) = 1 - 2 * qa k := M.F_invF hmem_a.1.le hmem_a.2.le
    have hFv2 : M.F (v2 k) = 1 - (qa k + q0 k) := M.F_invF hmem_2.1.le hmem_2.2.le
    have hva_cc : va k ∈ Icc M.a 1 := M.invF_mem hmem_a.1.le hmem_a.2.le
    have hv2_cc : v2 k ∈ Icc M.a 1 := M.invF_mem hmem_2.1.le hmem_2.2.le
    have hqa_pos : 0 < qa k := hγk.1
    have hqa_q0 : qa k < q0 k := hγk.2.1
    have hq0_That : q0 k < That k := hγk.2.2.1
    have hThat_half : That k < 1 / 2 := hγk.2.2.2.1
    have hva_lt1 : va k < 1 := by
      by_contra hle; push Not at hle
      have : va k = 1 := le_antisymm hva_cc.2 hle
      rw [this, M.hF_1] at hFva; linarith [hmem_a.2]
    have hFw : M.F (w k) = 1 - 2 * asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := by
      unfold asymQw; rw [hwk]; ring
    have hw_lt_v2 : w k < v2 k := by
      have hlt : M.F (w k) < M.F (v2 k) := by
        rw [hFw, hFv2]
        have hq0_lt := hq0_That
        dsimp only [qa, q0, That] at hq0_lt ⊢
        unfold asymThat at hq0_lt
        unfold asymQa
        linarith
      by_contra hle; push Not at hle
      have := M.F_strictMonoOn.monotoneOn hv2_cc ⟨(lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le, hk.2.2.2.2.2.1.2.le⟩ hle
      linarith
    have hv2_lt_va : v2 k < va k := by
      have hlt : M.F (v2 k) < M.F (va k) := by rw [hFv2, hFva]; linarith
      by_contra hle; push Not at hle
      have := M.F_strictMonoOn.monotoneOn hva_cc hv2_cc hle; linarith
    have hden_pos : 0 < (1 - qa k) ^ (ns k - 1) - barx k := by
      dsimp only [barx]; rw [← hγk.2.2.2.2.1]
      exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith) (by linarith) (by have := hk.1; omega))
    have hFHc : ContinuousOn (fun v => (qa k + M.F v) ^ (ns k - 1)) (Icc (v2 k) (va k)) :=
      (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hv2_cc.1 hva_cc.2))).pow _
    have hI_pos : 0 < ∫ v in v2 k..va k, ((qa k + M.F v) ^ (ns k - 1) - barx k) := by
      apply intervalIntegral.integral_pos hv2_lt_va (hFHc.sub continuousOn_const)
      · intro v hv
        have hFv : M.F (v2 k) ≤ M.F v := M.F_strictMonoOn.monotoneOn hv2_cc ⟨le_trans hv2_cc.1 hv.1.le, le_trans hv.2 hva_cc.2⟩ hv.1.le
        dsimp only [Pi.sub_apply, barx]; rw [← hγk.2.2.2.2.1]
        linarith [pow_le_pow_left₀ (by linarith) (by linarith [hFv2] : 1 - q0 k ≤ qa k + M.F v) (ns k - 1)]
      · refine ⟨(v2 k + va k) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        have hFv : M.F (v2 k) < M.F ((v2 k + va k) / 2) := M.F_strictMonoOn hv2_cc
          ⟨by linarith [hv2_cc.1, hv2_lt_va], by linarith [hva_cc.2, hv2_lt_va]⟩ (by linarith)
        dsimp only [Pi.sub_apply, barx]; rw [← hγk.2.2.2.2.1]
        linarith [pow_lt_pow_left₀ (by linarith [hFv2] : 1 - q0 k < qa k + M.F ((v2 k + va k) / 2))
          (by linarith) (by have := hk.1; omega : ns k - 1 ≠ 0)]
    have hI_lt : ∫ v in v2 k..va k, ((qa k + M.F v) ^ (ns k - 1) - barx k) <
        (va k - v2 k) * ((1 - qa k) ^ (ns k - 1) - barx k) := by
      have hsub : 0 < ∫ v in v2 k..va k, ((1 - qa k) ^ (ns k - 1) - (qa k + M.F v) ^ (ns k - 1)) := by
        apply intervalIntegral.integral_pos hv2_lt_va (continuousOn_const.sub hFHc)
        · intro v hv
          have hFv : M.F v ≤ M.F (va k) := M.F_strictMonoOn.monotoneOn ⟨le_trans hv2_cc.1 hv.1.le, le_trans hv.2 hva_cc.2⟩ hva_cc hv.2
          simp only [Pi.sub_apply]
          have hnn : 0 ≤ qa k + M.F v := by linarith [(M.F_mem_Icc ⟨le_trans hv2_cc.1 hv.1.le, le_trans hv.2 hva_cc.2⟩).1]
          linarith [pow_le_pow_left₀ hnn (by linarith [hFva] : qa k + M.F v ≤ 1 - qa k) (ns k - 1)]
        · refine ⟨(v2 k + va k) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          have hFv : M.F ((v2 k + va k) / 2) < M.F (va k) := M.F_strictMonoOn
            ⟨by linarith [hv2_cc.1, hv2_lt_va], by linarith [hva_cc.2, hv2_lt_va]⟩ hva_cc (by linarith)
          simp only [Pi.sub_apply]
          have hnn : 0 ≤ qa k + M.F ((v2 k + va k) / 2) := by
            linarith [(M.F_mem_Icc (v := (v2 k + va k) / 2) ⟨by linarith [hv2_cc.1, hv2_lt_va], by linarith [hva_cc.2, hv2_lt_va]⟩).1]
          linarith [pow_lt_pow_left₀ (by linarith [hFva] : qa k + M.F ((v2 k + va k) / 2) < 1 - qa k) hnn
            (by have := hk.1; omega : ns k - 1 ≠ 0)]
      have hiG : IntervalIntegrable (fun v => (qa k + M.F v) ^ (ns k - 1)) volume (v2 k) (va k) :=
        (hFHc.mono (by rw [uIcc_of_le hv2_lt_va.le])).intervalIntegrable
      rw [intervalIntegral.integral_sub intervalIntegrable_const hiG, intervalIntegral.integral_const, smul_eq_mul] at hsub
      rw [intervalIntegral.integral_sub hiG intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
      linarith
    have hβ_va : β k < va k := by
      dsimp [β]; unfold asymBeta; linarith [div_pos hI_pos hden_pos]
    have hv2_β : v2 k < β k := by
      dsimp [β]; unfold asymBeta
      have := (div_lt_iff₀ hden_pos).mpr hI_lt; linarith
    have hbal_β : (β k - rH k) * barx k + (va k - β k) * (1 - qa k) ^ (ns k - 1) =
        (v2 k - rH k) * barx k + ∫ t in v2 k..va k, (qa k + M.F t) ^ (ns k - 1) := by
      have h1 : (va k - β k) * ((1 - qa k) ^ (ns k - 1) - barx k) =
          ∫ t in v2 k..va k, ((qa k + M.F t) ^ (ns k - 1) - barx k) := by
        have hβd : va k - β k = (∫ t in v2 k..va k, ((qa k + M.F t) ^ (ns k - 1) - barx k)) /
            ((1 - qa k) ^ (ns k - 1) - barx k) := by dsimp [β]; unfold asymBeta; ring
        rw [hβd, div_mul_cancel₀ _ hden_pos.ne']
      rw [intervalIntegral.integral_sub ((hFHc.mono (by rw [uIcc_of_le hv2_lt_va.le])).intervalIntegrable)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at h1
      linarith only [h1]
    exact ⟨hv0k.1, hv0k.2.1, hv0k.2.2.1, hv0k.2.2.2.1, hw_lt_v2, hv2_β, hβ_va, hva_lt1,
      hFva, hFv2, hv0k.2.2.2.2.1, hv0k.2.2.2.2.2, hbal_β⟩
  have hv2w_lim : Tendsto (fun k => (v2 k - w k) / δn k) atTop (nhds ((u - br_gamma u) / M.f rH_lim)) := by
    refine br_F_gap_tendsto M haH hrH1 hw_lim hv2_lim ?_ ?_
    · filter_upwards [hdom, hcoords_ev, hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
        with k hk hc hAn5
      exact ⟨by linarith [M.ha0, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1], hc.2.2.2.2.1.le,
        by linarith [hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1],
        div_pos (by linarith) (by have := hk.1; positivity)⟩
    · refine ((tendsto_const_nhds (x := u)).sub hγ.2).congr' ?_
      filter_upwards [hdom, hW_ev, hcoords_ev,
        hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))]
        with k hk hwk hc hAn5
      have hδpos : 0 < asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k) := div_pos (by linarith) (by have := hk.1; positivity)
      have hFw : M.F (w k) = 1 - 2 * asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := by
        unfold asymQw; rw [hwk]; ring
      rw [hc.2.2.2.2.2.2.2.2.2.1, hFw]; dsimp only [qa, q0, δn]; unfold asymQa asymGammaN; field_simp [hδpos.ne']; ring
  have hv2r_lim : Tendsto (fun k => (v2 k - rH k) / δn k) atTop (nhds ((τ + u - br_gamma u) / M.f rH_lim)) := by
    have h := hv0.2.2.2.1.add hv2w_lim
    rw [show τ / M.f rH_lim + (u - br_gamma u) / M.f rH_lim = (τ + u - br_gamma u) / M.f rH_lim by ring] at h
    exact h.congr (fun k => by ring)
  exact ⟨hcoords_ev, hv2_lim, hva_lim, hv2r_lim⟩

/-- Pointwise `IsSR` of seller 0's `O(1/n)` straddling-pool deviation `(asymDevMech, br_spa rH)`
under `asymDevVisit` at a single buyer count `n ≥ 2`. -/
private lemma duopoly_tau_dev_isSR (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rL rH u : ℝ}
    (hqa0 : 0 < asymQa M (fun _ => rL) (fun _ => rH) u n)
    (hqa_q0 : asymQa M (fun _ => rL) (fun _ => rH) u n < asymQ0 M (fun _ => rL) (fun _ => rH) u n)
    (hq0_That : asymQ0 M (fun _ => rL) (fun _ => rH) u n < asymThat M (fun _ => rL) (fun _ => rH) u n)
    (hThat5 : asymThat M (fun _ => rL) (fun _ => rH) u n < 1 / 2)
    (hbarx : (1 - asymQ0 M (fun _ => rL) (fun _ => rH) u n) ^ (n - 1) = asymBarX M (fun _ => rL) (fun _ => rH) u n)
    (hv0_a : M.a < asymV0 M (fun _ => rL) (fun _ => rH) u n)
    (hv0_rH : asymV0 M (fun _ => rL) (fun _ => rH) u n < rH)
    (hrH_vh : rH < asymVhat M (fun _ => rL) (fun _ => rH) u n)
    (hvh_v2 : asymVhat M (fun _ => rL) (fun _ => rH) u n < asymV2 M (fun _ => rL) (fun _ => rH) u n)
    (hv2_β : asymV2 M (fun _ => rL) (fun _ => rH) u n < asymBeta M (fun _ => rL) (fun _ => rH) u n)
    (hβ_va : asymBeta M (fun _ => rL) (fun _ => rH) u n < asymVa M (fun _ => rL) (fun _ => rH) u n)
    (hva_1 : asymVa M (fun _ => rL) (fun _ => rH) u n < 1)
    (hFva : M.F (asymVa M (fun _ => rL) (fun _ => rH) u n) = 1 - 2 * asymQa M (fun _ => rL) (fun _ => rH) u n)
    (hFv2 : M.F (asymV2 M (fun _ => rL) (fun _ => rH) u n) =
      1 - (asymQa M (fun _ => rL) (fun _ => rH) u n + asymQ0 M (fun _ => rL) (fun _ => rH) u n))
    (hFvh : M.F (asymVhat M (fun _ => rL) (fun _ => rH) u n) =
      1 - (asymThat M (fun _ => rL) (fun _ => rH) u n + asymQ0 M (fun _ => rL) (fun _ => rH) u n))
    (heq20 : ∫ v in asymV0 M (fun _ => rL) (fun _ => rH) u n..asymVhat M (fun _ => rL) (fun _ => rH) u n,
      (asymQ0 M (fun _ => rL) (fun _ => rH) u n + M.F v) ^ (n - 1) =
      (asymVhat M (fun _ => rL) (fun _ => rH) u n - rH) * (1 - asymQ0 M (fun _ => rL) (fun _ => rH) u n) ^ (n - 1))
    (hbal_β : (asymBeta M (fun _ => rL) (fun _ => rH) u n - rH) * asymBarX M (fun _ => rL) (fun _ => rH) u n +
      (asymVa M (fun _ => rL) (fun _ => rH) u n - asymBeta M (fun _ => rL) (fun _ => rH) u n) *
        (1 - asymQa M (fun _ => rL) (fun _ => rH) u n) ^ (n - 1) =
      (asymV2 M (fun _ => rL) (fun _ => rH) u n - rH) * asymBarX M (fun _ => rL) (fun _ => rH) u n +
        ∫ t in asymV2 M (fun _ => rL) (fun _ => rH) u n..asymVa M (fun _ => rL) (fun _ => rH) u n,
          (asymQa M (fun _ => rL) (fun _ => rH) u n + M.F t) ^ (n - 1)) :
    let Mn := M.br_atN n
    IsSR Mn (fun j => if j = seller0 Mn then asymDevMech M (fun _ => rL) (fun _ => rH) u n else br_spa rH)
      (asymDevVisit Mn (fun _ => rL) (fun _ => rH) u n) := by
  intro Mn
  have hMn_m : Mn.m = 2 := hm
  set rLc : ℕ → ℝ := fun _ => rL
  set rHc : ℕ → ℝ := fun _ => rH
  set v0 := asymV0 M rLc rHc u n
  set vh := asymVhat M rLc rHc u n
  set v2 := asymV2 M rLc rHc u n
  set β := asymBeta M rLc rHc u n
  set va := asymVa M rLc rHc u n
  set qa := asymQa M rLc rHc u n
  set q0 := asymQ0 M rLc rHc u n
  set barx := asymBarX M rLc rHc u n
  set θd := asymDevVisit Mn rLc rHc u n
  have hv0_0 : 0 < v0 := lt_of_le_of_lt M.ha0 hv0_a
  have hv2_va : v2 < va := lt_trans hv2_β hβ_va
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hFLc : ContinuousOn (fun t => (q0 + M.F t) ^ (n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hFHc : ContinuousOn (fun t => (qa + M.F t) ^ (n - 1)) (Icc 0 1) := (continuousOn_const.add hFc).pow _
  have hFL_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ q0 + M.F t := fun t ht => by
    linarith [(br_F_mem_Icc_zero_one M ht).1, hqa0, hqa_q0]
  have hFL_le : ∀ t ∈ Icc (0 : ℝ) vh, (q0 + M.F t) ^ (n - 1) ≤ barx := fun t ht => by
    rw [← hbarx]
    have hFt := br_F_monotoneOn_zero_one M ⟨ht.1, by linarith [ht.2, hvh_v2, hv2_va, hva_1]⟩
      ⟨by linarith [hv0_0, hv0_rH, hrH_vh], by linarith [hvh_v2, hv2_va, hva_1]⟩ ht.2
    exact pow_le_pow_left₀ (hFL_nn t ⟨ht.1, by linarith [ht.2, hvh_v2, hv2_va, hva_1]⟩)
      (by linarith [hFvh, hq0_That]) _
  have hFH_range : ∀ t ∈ Icc v2 va, barx ≤ (qa + M.F t) ^ (n - 1) ∧ (qa + M.F t) ^ (n - 1) ≤ (1 - qa) ^ (n - 1) := by
    intro t ht
    have ht_mem : t ∈ Icc M.a 1 := ⟨by linarith [hv0_a, hv0_rH, hrH_vh, hvh_v2, ht.1], le_trans ht.2 hva_1.le⟩
    have h1 := M.F_strictMonoOn.monotoneOn ⟨by linarith [hv0_a, hv0_rH, hrH_vh, hvh_v2], le_trans hv2_va.le hva_1.le⟩ ht_mem ht.1
    have h2 := M.F_strictMonoOn.monotoneOn ht_mem ⟨by linarith [hv0_a, hv0_rH, hrH_vh, hvh_v2, hv2_va], hva_1.le⟩ ht.2
    rw [← hbarx]
    exact ⟨pow_le_pow_left₀ (by linarith [hq0_That, hThat5]) (by linarith [hFv2]) _,
           pow_le_pow_left₀ (by linarith [hq0_That, hThat5]) (by linarith [hFva]) _⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv j k hjpos
  have hv01 : 0 ≤ v ∧ v ≤ 1 := ⟨le_trans M.ha0 hv.1, hv.2⟩
  have hs := br_surplus_asymDev M hm hn hv0_0 hv0_rH hrH_vh hvh_v2 hv2_β hβ_va hva_1 hFva hFv2 hFvh hbarx heq20 hv01.1 hv01.2
  have hs1 : surplus Mn (asymDevMech M rLc rHc u n) (effDist Mn θd (seller0 Mn)) v =
      (if v ≤ v0 then 0
       else if v ≤ vh then ∫ t in v0..v, (q0 + M.F t) ^ (n - 1)
       else if v ≤ β then (v - rH) * barx
       else if v ≤ va then (β - rH) * barx + (v - β) * (1 - qa) ^ (n - 1)
       else (β - rH) * barx + (va - β) * (1 - qa) ^ (n - 1) + ∫ t in va..v, br_Ah M t ^ (n - 1)) := hs.1
  have hs2 : ∀ j' : Fin Mn.m, j' ≠ seller0 Mn →
      surplus Mn (br_spa rH) (effDist Mn θd j') v =
        (if v ≤ rH then 0
         else if v ≤ v2 then (v - rH) * barx
         else if v ≤ va then (v2 - rH) * barx + ∫ t in v2..v, (qa + M.F t) ^ (n - 1)
         else (v2 - rH) * barx + (∫ t in v2..va, (qa + M.F t) ^ (n - 1)) + ∫ t in va..v, br_Ah M t ^ (n - 1)) := hs.2
  have hcomp_L_ge_H : v ≤ v2 ∨ va ≤ v → ∀ j' : Fin Mn.m, j' ≠ seller0 Mn →
      surplus Mn (br_spa rH) (effDist Mn θd j') v ≤ surplus Mn (asymDevMech M rLc rHc u n) (effDist Mn θd (seller0 Mn)) v := by
    intro hcase j' hj'
    rw [hs1, hs2 j' hj']
    rcases hcase with hv2 | hva
    · by_cases h1 : v ≤ v0
      · simp only [h1, show v ≤ rH by linarith, ↓reduceIte]; exact le_rfl
      · push Not at h1
        by_cases h2 : v ≤ vh
        · by_cases hr : v ≤ rH
          · simp only [not_le.mpr h1, h2, hr, ↓reduceIte]
            exact intervalIntegral.integral_nonneg h1.le fun t ht => pow_nonneg (hFL_nn t ⟨by linarith [ht.1], by linarith [ht.2]⟩) _
          · push Not at hr
            simp only [not_le.mpr h1, h2, not_le.mpr hr, hv2, ↓reduceIte]
            have hi1 : IntervalIntegrable (fun t => (q0 + M.F t) ^ (n - 1)) volume v0 v :=
              (hFLc.mono (by rw [uIcc_of_le h1.le]; exact Icc_subset_Icc hv0_0.le hv01.2)).intervalIntegrable
            have hi2 : IntervalIntegrable (fun t => (q0 + M.F t) ^ (n - 1)) volume v vh :=
              (hFLc.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc hv01.1 (by linarith [hvh_v2, hv2_va, hva_1]))).intervalIntegrable
            have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
            have hle : ∫ t in v..vh, (q0 + M.F t) ^ (n - 1) ≤ (vh - v) * barx := by
              have hc' : ∫ _ in v..vh, barx = (vh - v) * barx := by rw [intervalIntegral.integral_const, smul_eq_mul]
              rw [← hc']
              exact intervalIntegral.integral_mono_on h2 hi2 intervalIntegrable_const fun t ht => hFL_le t ⟨by linarith [ht.1], ht.2⟩
            have he20' : ∫ t in v0..vh, (q0 + M.F t) ^ (n - 1) = (vh - rH) * barx := by rw [← hbarx]; exact heq20
            linarith only [hsp, he20', hle]
        · push Not at h2
          simp only [not_le.mpr h1, not_le.mpr h2, show v ≤ β by linarith, not_le.mpr (lt_trans hrH_vh h2), hv2, ↓reduceIte]
          exact le_rfl
    · by_cases hveq : v = va
      · subst hveq
        simp only [not_le.mpr (by linarith : v0 < va), not_le.mpr (lt_trans hvh_v2 hv2_va),
          not_le.mpr hβ_va, le_rfl, not_le.mpr (by linarith : rH < va), not_le.mpr hv2_va, ↓reduceIte]
        linarith only [hbal_β]
      · have hvgt : va < v := lt_of_le_of_ne hva (Ne.symm hveq)
        simp only [not_le.mpr (by linarith : v0 < v), not_le.mpr (by linarith : vh < v),
          not_le.mpr (lt_trans hβ_va hvgt), not_le.mpr hvgt, not_le.mpr (by linarith : rH < v),
          not_le.mpr (lt_trans hv2_va hvgt), ↓reduceIte]
        linarith only [hbal_β]
  have hcomp_H_ge_L : v2 < v → ∀ j' : Fin Mn.m, j' ≠ seller0 Mn →
      surplus Mn (asymDevMech M rLc rHc u n) (effDist Mn θd (seller0 Mn)) v ≤ surplus Mn (br_spa rH) (effDist Mn θd j') v := by
    intro hv2 j' hj'
    rw [hs1, hs2 j' hj']
    by_cases hva : v ≤ va
    · simp only [not_le.mpr (by linarith : v0 < v), not_le.mpr (lt_trans hvh_v2 hv2), hva,
        not_le.mpr (by linarith : rH < v), not_le.mpr hv2, ↓reduceIte]
      by_cases hβ : v ≤ β
      · simp only [hβ, ↓reduceIte]
        have hi : IntervalIntegrable (fun t => (qa + M.F t) ^ (n - 1)) volume v2 v :=
          (hFHc.mono (by rw [uIcc_of_le hv2.le]; exact Icc_subset_Icc (by linarith [hv0_0, hv0_rH, hrH_vh, hvh_v2]) hv01.2)).intervalIntegrable
        have hle : (v - v2) * barx ≤ ∫ t in v2..v, (qa + M.F t) ^ (n - 1) := by
          have hc' : ∫ _ in v2..v, barx = (v - v2) * barx := by rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc']
          exact intervalIntegral.integral_mono_on hv2.le intervalIntegrable_const hi fun t ht =>
            (hFH_range t ⟨ht.1, le_trans ht.2 hva⟩).1
        linarith only [hle]
      · push Not at hβ
        simp only [not_le.mpr hβ, ↓reduceIte]
        have hi1 : IntervalIntegrable (fun t => (qa + M.F t) ^ (n - 1)) volume v2 v :=
          (hFHc.mono (by rw [uIcc_of_le hv2.le]; exact Icc_subset_Icc (by linarith [hv0_0, hv0_rH, hrH_vh, hvh_v2]) hv01.2)).intervalIntegrable
        have hi2 : IntervalIntegrable (fun t => (qa + M.F t) ^ (n - 1)) volume v va :=
          (hFHc.mono (by rw [uIcc_of_le hva]; exact Icc_subset_Icc hv01.1 hva_1.le)).intervalIntegrable
        have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have hle : ∫ t in v..va, (qa + M.F t) ^ (n - 1) ≤ (va - v) * (1 - qa) ^ (n - 1) := by
          have hc' : ∫ _ in v..va, (1 - qa) ^ (n - 1) = (va - v) * (1 - qa) ^ (n - 1) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [← hc']
          exact intervalIntegral.integral_mono_on hva hi2 intervalIntegrable_const fun t ht =>
            (hFH_range t ⟨le_trans hv2.le ht.1, ht.2⟩).2
        linarith only [hsp, hbal_β, hle]
    · push Not at hva
      simp only [not_le.mpr (by linarith : v0 < v), not_le.mpr (lt_trans hvh_v2 hv2),
        not_le.mpr (lt_trans hβ_va hva), not_le.mpr hva, not_le.mpr (by linarith : rH < v),
        not_le.mpr hv2, ↓reduceIte]
      linarith only [hbal_β]
  by_cases hj0 : j = seller0 Mn
  · subst hj0
    by_cases hk0 : k = seller0 Mn
    · subst hk0; exact le_rfl
    · simp only [↓reduceIte, hk0]
      have hcase : v ≤ v2 ∨ va ≤ v := by
        by_contra hnot; push Not at hnot
        have h0 : θd.θ (seller0 Mn) v = 0 := by
          dsimp [θd]; unfold asymDevVisit; rw [br_visit_seller0]
          rw [show asymV2 Mn rLc rHc u n = v2 from rfl, show asymVa Mn rLc rHc u n = va from rfl]
          simp [not_le.mpr hnot.1, hnot.2]
        linarith
      exact hcomp_L_ge_H hcase k hk0
  · by_cases hk0 : k = seller0 Mn
    · subst hk0; simp only [↓reduceIte, hj0]
      have hv2 : v2 < v := by
        by_contra hle; push Not at hle
        have h0 : θd.θ j v = 0 := by
          dsimp [θd]; unfold asymDevVisit; rw [br_visit_rival Mn hMn_m _ _ _ _ hj0]
          rw [show asymV2 Mn rLc rHc u n = v2 from rfl]; simp [hle]
        linarith
      exact hcomp_H_ge_L hv2 j hj0
    · rw [duopoly_eq_rivalIdx hMn_m hj0, duopoly_eq_rivalIdx hMn_m hk0]

/-- Error-block integrals (`hL6`, `hL7`, `hL8`) in `duopoly_tau_rev_limit` vanish relative to `An^n`. -/
private lemma duopoly_tau_err_blocks (M : Market) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL rH w : ℕ → ℝ} {rH_lim τ u : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hu : 0 < u) (huγ_pos : 0 < u + br_gamma u) (huγ_lt : u + br_gamma u < τ)
    (hfeas : (τ - u - br_gamma u) * Real.exp (-br_gamma u) < Real.exp (-u))
    (hrH_lim : Tendsto rH atTop (nhds rH_lim)) (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL k ∧ rL k < rH k ∧ rH k < 1 ∧
      M.a < rH k ∧ w k ∈ Ioo (rH k) 1 ∧ br_cutoffPhi M (rL k) (rH k) (ns k) (w k) = 0)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ)))
    (hqw_lim : Tendsto (fun k => asymQw M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds ((1 - M.F rH_lim) / 2)))
    (hAn_lim : Tendsto (fun k => asymAn M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds (1 - (1 - M.F rH_lim) / 2)))
    (h1T_pow : Tendsto (fun k => (1 - asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)) ^ (ns k) /
      asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k)) atTop (nhds (Real.exp (-u))))
    (h1a_pow : Tendsto (fun k => (1 - asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k)) ^ (ns k) /
      asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k)) atTop (nhds (Real.exp u))) :
    Tendsto (fun k =>
      (∫ v in rL k..w k, ((ns k : ℝ) * (asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) - ((1 - M.F (w k)) / 2 + M.F v)) +
        ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) /
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k)) atTop (nhds 0) ∧
    Tendsto (fun k =>
      (∫ v in asymV0 M (fun _ => rL k) (fun _ => rH k) u (ns k)..asymVhat M (fun _ => rL k) (fun _ => rH k) u (ns k),
        ((ns k : ℝ) * ((1 - asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)) -
          (asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k) + M.F v)) +
          (asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k) + M.F v)) *
        (asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k) + M.F v) ^ (ns k - 1)) /
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k)) atTop (nhds 0) ∧
    Tendsto (fun k =>
      (∫ v in w k..asymVa M (fun _ => rL k) (fun _ => rH k) u (ns k),
        ((ns k : ℝ) * ((1 - asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k)) - br_Ah M v) + br_Ah M v) *
        br_Ah M v ^ (ns k - 1)) /
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k)) atTop (nhds 0) := by
  obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
  have hFH_pos : 0 < M.F rH_lim := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨haH.le, hrH1.le⟩ haH
  have hFH_lt1 : M.F rH_lim < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨haH.le, hrH1.le⟩ (right_mem_Icc.mpr M.ha1.le) hrH1
  set v0 : ℕ → ℝ := fun k => asymV0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set vh : ℕ → ℝ := fun k => asymVhat M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set va : ℕ → ℝ := fun k => asymVa M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set qa : ℕ → ℝ := fun k => asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set q0 : ℕ → ℝ := fun k => asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set That : ℕ → ℝ := fun k => asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set An : ℕ → ℝ := fun k => asymAn M (fun _ => rL k) (fun _ => rH k) (ns k)
  have hW_ev : ∀ᶠ k in atTop, asymW M (fun _ => rL k) (fun _ => rH k) (ns k) = w k := by
    filter_upwards [hdom] with k hk
    exact duopoly_asymW_eq M hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2
  have hAn_eq_ev : ∀ᶠ k in atTop, An k = br_Ah M (w k) := by
    filter_upwards [hW_ev] with k hwk; dsimp only [An]; unfold asymAn asymQw br_Ah; rw [hwk]; ring
  have hγ := duopoly_tau_gammaN_tendsto M hns haH hrH1 hu hw_lim hdom
  have hco := duopoly_tau_coords M hns haH hrH1 hτ0 hτ1 hu huγ_pos huγ_lt hfeas hrH_lim hw_lim hdom hα_lim
  have hAnH_pos : 0 < 1 - (1 - M.F rH_lim) / 2 := by linarith
  have hAn_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) < An k :=
    hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))
  have hinv_n : Tendsto (fun k => 2 / (((ns k : ℝ) + 1) * fmin)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_natCast_atTop_atTop.comp hns).atTop_add tendsto_const_nhds).atTop_mul_const hfmin)
  have hL6 : Tendsto (fun k =>
      (∫ v in rL k..w k, ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) + ((1 - M.F (w k)) / 2 + M.F v)) *
        ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) / An k ^ (ns k)) atTop (nhds 0) := by
    have hqAn_lim : Tendsto (fun k => asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) / An k)
        atTop (nhds (((1 - M.F rH_lim) / 2) / (1 - (1 - M.F rH_lim) / 2))) := hqw_lim.div hAn_lim hAnH_pos.ne'
    set ρ0 : ℝ := (((1 - M.F rH_lim) / 2) / (1 - (1 - M.F rH_lim) / 2) + 1) / 2
    have hqAn_lt1 : ((1 - M.F rH_lim) / 2) / (1 - (1 - M.F rH_lim) / 2) < 1 := by rw [div_lt_one hAnH_pos]; linarith
    have hρ0_lt1 : ρ0 < 1 := by dsimp [ρ0]; linarith
    have hρ0_nn : 0 ≤ ρ0 := by
      have : 0 ≤ ((1 - M.F rH_lim) / 2) / (1 - (1 - M.F rH_lim) / 2) := div_nonneg (by linarith) hAnH_pos.le
      dsimp [ρ0]; linarith
    have hsub_lim : Tendsto (fun k => ((ns k : ℝ) + 1) * ρ0 ^ (ns k - 1)) atTop (nhds 0) := by
      have h1 := ((tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := ρ0) hρ0_nn hρ0_lt1).comp
        (tendsto_sub_atTop_nat 1)).comp hns
      have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0_nn hρ0_lt1).comp (tendsto_sub_atTop_nat 1)).comp hns
      have hsum := h1.add (h2.const_mul 2)
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [hdom] with k hk
      simp only [Function.comp_apply, pow_one, Nat.cast_sub (by have := hk.1; omega : 1 ≤ ns k), Nat.cast_one]; ring
    have hhi : Tendsto (fun k => 2 * An k / (((ns k : ℝ) + 1) * fmin) + ((ns k : ℝ) + 1) * ρ0 ^ (ns k - 1))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun k => 2 * An k / (((ns k : ℝ) + 1) * fmin)) atTop (nhds 0) := by
        have h := hAn_lim.mul hinv_n; rw [mul_zero] at h; exact h.congr (fun k => by ring)
      simpa using h1.add hsub_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hdom, hAn_half, hAn_eq_ev] with k hk hAn5 hAne
      have hwa : M.a < w k := lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1
      refine div_nonneg (intervalIntegral.integral_nonneg (lt_trans hk.2.2.1 hk.2.2.2.2.2.1.1).le fun v hv => ?_)
        (pow_pos (by linarith : 0 < An k) _).le
      have hv_mem : v ∈ Icc (0 : ℝ) 1 := ⟨le_trans hk.2.1 hv.1, le_trans hv.2 hk.2.2.2.2.2.1.2.le⟩
      have hFw := (M.F_mem_Icc ⟨hwa.le, hk.2.2.2.2.2.1.2.le⟩).2
      have hG_nn : 0 ≤ (1 - M.F (w k)) / 2 + M.F v := by linarith [(br_F_mem_Icc_zero_one M hv_mem).1]
      have hG_le : (1 - M.F (w k)) / 2 + M.F v ≤ An k := by
        rw [hAne]; unfold br_Ah
        have := br_F_monotoneOn_zero_one M hv_mem ⟨le_trans M.ha0 hwa.le, hk.2.2.2.2.2.1.2.le⟩ hv.2; linarith
      exact mul_nonneg (by nlinarith [show (0 : ℝ) ≤ (ns k : ℝ) by positivity]) (pow_nonneg hG_nn _)
    · filter_upwards [hdom, hW_ev, hAn_half, hAn_eq_ev,
        hqAn_lim.eventually (Iio_mem_nhds (by dsimp only [ρ0]; linarith [hqAn_lt1] :
          ((1 - M.F rH_lim) / 2) / (1 - (1 - M.F rH_lim) / 2) < ρ0))] with k hk hwk hAn5 hAne hqAn_lt
      have hwa : M.a < w k := lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1
      set uL := max (rL k) M.a
      have huL_ge_rL : rL k ≤ uL := le_max_left _ _
      have huL_ge_a : M.a ≤ uL := le_max_right _ _
      have huL_le_w : uL ≤ w k := max_le (lt_trans hk.2.2.1 hk.2.2.2.2.2.1.1).le hwa.le
      have hAn_pos : 0 < An k := by linarith
      have hG_cont : ContinuousOn (fun v => (1 - M.F (w k)) / 2 + M.F v) (Icc (rL k) (w k)) :=
        continuousOn_const.add ((br_F_continuousOn_zero_one M).mono (Icc_subset_Icc hk.2.1 hk.2.2.2.2.2.1.2.le))
      have hIc : ContinuousOn (fun v => ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) +
          ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) (Icc (rL k) (w k)) :=
        ((continuousOn_const.mul (continuousOn_const.sub hG_cont)).add hG_cont).mul (hG_cont.pow _)
      have hi1 : IntervalIntegrable (fun v => ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) +
          ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) volume (rL k) uL :=
        (hIc.mono (by rw [uIcc_of_le huL_ge_rL]; exact Icc_subset_Icc le_rfl huL_le_w)).intervalIntegrable
      have hi2 : IntervalIntegrable (fun v => ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) +
          ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) volume uL (w k) :=
        (hIc.mono (by rw [uIcc_of_le huL_le_w]; exact Icc_subset_Icc huL_ge_rL le_rfl)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, add_div]
      have hbd := br_block_err_bounds (ns k) (by have := hk.1; omega) huL_le_w
        (G := fun v => (1 - M.F (w k)) / 2 + M.F v) (g := M.f)
        (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc huL_ge_a hk.2.2.2.2.2.1.2.le)))
        (M.hf_cont.mono (Icc_subset_Icc huL_ge_a hk.2.2.2.2.2.1.2.le))
        (fun v hv => (M.hF_deriv_open v ⟨lt_of_le_of_lt huL_ge_a hv.1, lt_of_lt_of_le hv.2 hk.2.2.2.2.2.1.2.le⟩).const_add _)
        hfmin (fun v hv => hf_lo v ⟨le_trans huL_ge_a hv.1, le_trans hv.2 hk.2.2.2.2.2.1.2.le⟩)
        (by linarith [(M.F_mem_Icc ⟨huL_ge_a, le_trans huL_le_w hk.2.2.2.2.2.1.2.le⟩).1, (M.F_mem_Icc ⟨hwa.le, hk.2.2.2.2.2.1.2.le⟩).2])
      have hGw : (1 - M.F (w k)) / 2 + M.F (w k) = An k := by rw [hAne]; unfold br_Ah; ring
      rw [hGw] at hbd
      have hpart2 : (∫ v in uL..w k, ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) +
          ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) / An k ^ (ns k) ≤
          2 * An k / (((ns k : ℝ) + 1) * fmin) := by
        have hstep := div_le_div_of_nonneg_right hbd.2 (pow_pos hAn_pos (ns k)).le
        have hsimp : 2 * An k ^ (ns k + 1) / (((ns k : ℝ) + 1) * fmin) / An k ^ (ns k) =
            2 * An k / (((ns k : ℝ) + 1) * fmin) := by
          rw [pow_succ]; field_simp [(pow_pos hAn_pos (ns k)).ne', (by positivity : (0 : ℝ) < ((ns k : ℝ) + 1) * fmin).ne']
        linarith
      have hpart1 : (∫ v in rL k..uL, ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) +
          ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1)) / An k ^ (ns k) ≤
          ((ns k : ℝ) + 1) * ρ0 ^ (ns k - 1) := by
        by_cases hLa : rL k ≤ M.a
        · have huL_eq : uL = M.a := max_eq_right hLa
          rw [huL_eq]
          set qwk := asymQw M (fun _ => rL k) (fun _ => rH k) (ns k)
          have hqwk_eq : (1 - M.F (w k)) / 2 = qwk := by dsimp [qwk]; unfold asymQw; rw [hwk]
          have hcongr : ∫ v in rL k..M.a, ((ns k : ℝ) * (An k - ((1 - M.F (w k)) / 2 + M.F v)) +
              ((1 - M.F (w k)) / 2 + M.F v)) * ((1 - M.F (w k)) / 2 + M.F v) ^ (ns k - 1) =
              (M.a - rL k) * (((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1)) := by
            rw [intervalIntegral_congr_Ioo hLa (g := fun _ => ((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1))
              (fun v hv => by rw [M.hF_below v hv.2.le, add_zero, hqwk_eq]), intervalIntegral.integral_const, smul_eq_mul]
          rw [hcongr]
          have hFw_mem := M.F_mem_Icc ⟨hwa.le, hk.2.2.2.2.2.1.2.le⟩
          have hqw_nn : 0 ≤ qwk := by rw [← hqwk_eq]; linarith [hFw_mem.2]
          have hqw_le : qwk ≤ An k := by rw [← hqwk_eq, hAne]; unfold br_Ah; linarith [hFw_mem.1]
          have hfac_le : (ns k : ℝ) * (An k - qwk) + qwk ≤ ((ns k : ℝ) + 1) * An k := by
            have : (0 : ℝ) ≤ (ns k : ℝ) := by positivity
            nlinarith only [hqw_nn, hqw_le, this]
          have hnum_le : (M.a - rL k) * (((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1)) ≤
              ((ns k : ℝ) + 1) * An k * qwk ^ (ns k - 1) := by
            have h1 : 0 ≤ ((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1) :=
              mul_nonneg (by nlinarith [show (0 : ℝ) ≤ (ns k : ℝ) by positivity]) (pow_nonneg hqw_nn _)
            calc (M.a - rL k) * (((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1))
                ≤ 1 * (((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1)) :=
                  mul_le_mul_of_nonneg_right (by linarith [M.ha1, hk.2.1]) h1
              _ = ((ns k : ℝ) * (An k - qwk) + qwk) * qwk ^ (ns k - 1) := one_mul _
              _ ≤ ((ns k : ℝ) + 1) * An k * qwk ^ (ns k - 1) := mul_le_mul_of_nonneg_right hfac_le (pow_nonneg hqw_nn _)
          have hpow_An : An k ^ (ns k) = An k * An k ^ (ns k - 1) := by
            rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by have := hk.1; omega)]
          have hstep := div_le_div_of_nonneg_right hnum_le (pow_pos hAn_pos (ns k)).le
          have hsimp : ((ns k : ℝ) + 1) * An k * qwk ^ (ns k - 1) / An k ^ (ns k) =
              ((ns k : ℝ) + 1) * (qwk / An k) ^ (ns k - 1) := by
            rw [hpow_An, div_pow]; field_simp [hAn_pos.ne', (pow_pos hAn_pos (ns k - 1)).ne']
          rw [hsimp] at hstep
          exact le_trans hstep (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg hqw_nn hAn_pos.le) hqAn_lt.le _) (by positivity))
        · push Not at hLa
          have huL_eq : uL = rL k := max_eq_left hLa.le
          rw [huL_eq, intervalIntegral.integral_same, zero_div]; positivity
      linarith
  have hL7 : Tendsto (fun k =>
      (∫ v in v0 k..vh k, ((ns k : ℝ) * ((1 - That k) - (q0 k + M.F v)) + (q0 k + M.F v)) *
        (q0 k + M.F v) ^ (ns k - 1)) / An k ^ (ns k)) atTop (nhds 0) := by
    have hhi : Tendsto (fun k => (2 / (((ns k : ℝ) + 1) * fmin)) * ((1 - That k) ^ (ns k) / An k ^ (ns k)))
        atTop (nhds 0) := by have h := hinv_n.mul h1T_pow; rwa [zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hdom, hγ.1, hco.1, hAn_half] with k hk hγk hck hAn5
      have hv0_vh : v0 k < vh k := lt_trans hck.2.1 hck.2.2.1
      have hvh1 : vh k < 1 := lt_trans hck.2.2.2.1 hk.2.2.2.2.2.1.2
      have hbd := br_block_err_bounds (ns k) (by have := hk.1; omega) hv0_vh.le
        (G := fun v => q0 k + M.F v) (g := M.f)
        (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hck.1.le hvh1.le)))
        (M.hf_cont.mono (Icc_subset_Icc hck.1.le hvh1.le))
        (fun v hv => (M.hF_deriv_open v ⟨lt_trans hck.1 hv.1, lt_trans hv.2 hvh1⟩).const_add _)
        hfmin (fun v hv => hf_lo v ⟨le_trans hck.1.le hv.1, le_trans hv.2 hvh1.le⟩)
        (by linarith [hγk.1, hγk.2.1, (M.F_mem_Icc ⟨hck.1.le, (lt_trans hv0_vh hvh1).le⟩).1])
      have hGvh : q0 k + M.F (vh k) = 1 - That k := by rw [hck.2.2.2.2.2.2.2.2.2.2.1]; ring
      rw [hGvh] at hbd; exact div_nonneg hbd.1 (pow_pos (by linarith : 0 < An k) _).le
    · filter_upwards [hdom, hγ.1, hco.1, hAn_half] with k hk hγk hck hAn5
      have hv0_vh : v0 k < vh k := lt_trans hck.2.1 hck.2.2.1
      have hvh1 : vh k < 1 := lt_trans hck.2.2.2.1 hk.2.2.2.2.2.1.2
      have hbd := br_block_err_bounds (ns k) (by have := hk.1; omega) hv0_vh.le
        (G := fun v => q0 k + M.F v) (g := M.f)
        (continuousOn_const.add (M.F_continuousOn.mono (Icc_subset_Icc hck.1.le hvh1.le)))
        (M.hf_cont.mono (Icc_subset_Icc hck.1.le hvh1.le))
        (fun v hv => (M.hF_deriv_open v ⟨lt_trans hck.1 hv.1, lt_trans hv.2 hvh1⟩).const_add _)
        hfmin (fun v hv => hf_lo v ⟨le_trans hck.1.le hv.1, le_trans hv.2 hvh1.le⟩)
        (by linarith [hγk.1, hγk.2.1, (M.F_mem_Icc ⟨hck.1.le, (lt_trans hv0_vh hvh1).le⟩).1])
      have hGvh : q0 k + M.F (vh k) = 1 - That k := by rw [hck.2.2.2.2.2.2.2.2.2.2.1]; ring
      rw [hGvh] at hbd
      have hstep := div_le_div_of_nonneg_right hbd.2 (pow_pos (by linarith : 0 < An k) (ns k)).le
      have h1T_le1 : 1 - That k ≤ 1 := by linarith [hγk.1, hγk.2.1, hγk.2.2.1]
      have h1T_nn : 0 ≤ 1 - That k := by linarith [hγk.2.2.2.1]
      have hpow_le : (1 - That k) ^ (ns k + 1) ≤ (1 - That k) ^ (ns k) := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h1T_nn _) h1T_le1
      calc (∫ v in v0 k..vh k, ((ns k : ℝ) * ((1 - That k) - (q0 k + M.F v)) + (q0 k + M.F v)) *
              (q0 k + M.F v) ^ (ns k - 1)) / An k ^ (ns k)
          ≤ 2 * (1 - That k) ^ (ns k + 1) / (((ns k : ℝ) + 1) * fmin) / An k ^ (ns k) := hstep
        _ ≤ 2 * (1 - That k) ^ (ns k) / (((ns k : ℝ) + 1) * fmin) / An k ^ (ns k) := by
            gcongr
        _ = (2 / (((ns k : ℝ) + 1) * fmin)) * ((1 - That k) ^ (ns k) / An k ^ (ns k)) := by ring
  have hL8 : Tendsto (fun k =>
      (∫ v in w k..va k, ((ns k : ℝ) * ((1 - qa k) - br_Ah M v) + br_Ah M v) * br_Ah M v ^ (ns k - 1)) /
        An k ^ (ns k)) atTop (nhds 0) := by
    have hhi : Tendsto (fun k => (2 * (2 / (((ns k : ℝ) + 1) * fmin))) * ((1 - qa k) ^ (ns k) / An k ^ (ns k)))
        atTop (nhds 0) := by have h := (hinv_n.const_mul 2).mul h1a_pow; rwa [mul_zero, zero_mul] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hdom, hγ.1, hco.1, hAn_half] with k hk hγk hck hAn5
      have hwa : M.a < w k := lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1
      have hw_va : w k < va k := lt_trans hck.2.2.2.2.1 (lt_trans hck.2.2.2.2.2.1 hck.2.2.2.2.2.2.1)
      have hva1 : va k < 1 := hck.2.2.2.2.2.2.2.1
      have hbd := br_block_err_bounds (ns k) (by have := hk.1; omega) hw_va.le
        (G := br_Ah M) (g := fun v => M.f v / 2)
        ((br_Ah_continuousOn M).mono (Icc_subset_Icc (le_trans M.ha0 hwa.le) hva1.le))
        ((M.hf_cont.mono (Icc_subset_Icc hwa.le hva1.le)).div_const 2)
        (fun v hv => br_Ah_hasDerivAt M ⟨lt_trans hwa hv.1, lt_trans hv.2 hva1⟩)
        (half_pos hfmin) (fun v hv => div_le_div_of_nonneg_right (hf_lo v ⟨le_trans hwa.le hv.1, le_trans hv.2 hva1.le⟩) (by norm_num))
        (br_Ah_pos M (le_trans M.ha0 hwa.le) hk.2.2.2.2.2.1.2.le).le
      have hGva : br_Ah M (va k) = 1 - qa k := by unfold br_Ah; rw [hck.2.2.2.2.2.2.2.2.1]; ring
      rw [hGva] at hbd; exact div_nonneg hbd.1 (pow_pos (by linarith : 0 < An k) _).le
    · filter_upwards [hdom, hγ.1, hco.1, hAn_half] with k hk hγk hck hAn5
      have hwa : M.a < w k := lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1
      have hw_va : w k < va k := lt_trans hck.2.2.2.2.1 (lt_trans hck.2.2.2.2.2.1 hck.2.2.2.2.2.2.1)
      have hva1 : va k < 1 := hck.2.2.2.2.2.2.2.1
      have hbd := br_block_err_bounds (ns k) (by have := hk.1; omega) hw_va.le
        (G := br_Ah M) (g := fun v => M.f v / 2)
        ((br_Ah_continuousOn M).mono (Icc_subset_Icc (le_trans M.ha0 hwa.le) hva1.le))
        ((M.hf_cont.mono (Icc_subset_Icc hwa.le hva1.le)).div_const 2)
        (fun v hv => br_Ah_hasDerivAt M ⟨lt_trans hwa hv.1, lt_trans hv.2 hva1⟩)
        (half_pos hfmin) (fun v hv => div_le_div_of_nonneg_right (hf_lo v ⟨le_trans hwa.le hv.1, le_trans hv.2 hva1.le⟩) (by norm_num))
        (br_Ah_pos M (le_trans M.ha0 hwa.le) hk.2.2.2.2.2.1.2.le).le
      have hGva : br_Ah M (va k) = 1 - qa k := by unfold br_Ah; rw [hck.2.2.2.2.2.2.2.2.1]; ring
      rw [hGva] at hbd
      have hstep := div_le_div_of_nonneg_right hbd.2 (pow_pos (by linarith : 0 < An k) (ns k)).le
      have h1a_le1 : 1 - qa k ≤ 1 := by linarith [hγk.1]
      have h1a_nn : 0 ≤ 1 - qa k := by linarith [hγk.2.1, hγk.2.2.1, hγk.2.2.2.1]
      have hpow_le : (1 - qa k) ^ (ns k + 1) ≤ (1 - qa k) ^ (ns k) := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h1a_nn _) h1a_le1
      calc (∫ v in w k..va k, ((ns k : ℝ) * ((1 - qa k) - br_Ah M v) + br_Ah M v) * br_Ah M v ^ (ns k - 1)) /
              An k ^ (ns k)
          ≤ 2 * (1 - qa k) ^ (ns k + 1) / (((ns k : ℝ) + 1) * (fmin / 2)) / An k ^ (ns k) := hstep
        _ ≤ 2 * (1 - qa k) ^ (ns k) / (((ns k : ℝ) + 1) * (fmin / 2)) / An k ^ (ns k) := by gcongr
        _ = (2 * (2 / (((ns k : ℝ) + 1) * fmin))) * ((1 - qa k) ^ (ns k) / An k ^ (ns k)) := by
            field_simp [hfmin.ne', (by positivity : (0 : ℝ) < (ns k : ℝ) + 1).ne',
              (pow_pos (by linarith : 0 < An k) (ns k)).ne']
  exact ⟨hL6, hL7, hL8⟩

/-- Rescaled revenue-gain limit along ANY subsequence `ns k → ∞` with `α_k^(ns k) → 1 - τ` (`τ ∈ (0, 1]`). -/
private lemma duopoly_tau_rev_limit (M : Market) (hm : M.m = 2) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL rH w : ℕ → ℝ} {rH_lim τ u : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hu : 0 < u) (huγ_pos : 0 < u + br_gamma u) (huγ_lt : u + br_gamma u < τ)
    (hfeas : (τ - u - br_gamma u) * Real.exp (-br_gamma u) < Real.exp (-u))
    (hrH_lim : Tendsto rH atTop (nhds rH_lim)) (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL k ∧ rL k < rH k ∧ rH k < 1 ∧
      M.a < rH k ∧ w k ∈ Ioo (rH k) 1 ∧ br_cutoffPhi M (rL k) (rH k) (ns k) (w k) = 0)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) :
    Tendsto (fun k =>
      let Mn := M.br_atN (ns k)
      (sellerRev Mn (asymDevMech M (fun _ => rL k) (fun _ => rH k) u (ns k))
          (asymDevVisit Mn (fun _ => rL k) (fun _ => rH k) u (ns k)) (seller0 Mn) -
       sellerRev Mn (br_spa (rL k)) (asymBaseVisit Mn (w k)) (seller0 Mn)) /
        br_Ah M (w k) ^ (ns k))
      atTop (nhds (rH_lim * ((τ - u - br_gamma u) * Real.exp (-br_gamma u) - Real.exp (-u) + (1 - τ)) +
        ((1 - M.F rH_lim) / (2 * M.f rH_lim)) *
          ((br_gamma u + 1 - τ - u) * Real.exp (-br_gamma u) + Real.exp u - (2 - τ)))) := by
  have hfH : 0 < M.f rH_lim := M.hf_pos rH_lim ⟨haH.le, hrH1.le⟩
  have hFH_pos : 0 < M.F rH_lim := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨haH.le, hrH1.le⟩ haH
  have hFH_lt1 : M.F rH_lim < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨haH.le, hrH1.le⟩ (right_mem_Icc.mpr M.ha1.le) hrH1
  set v0 : ℕ → ℝ := fun k => asymV0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set vh : ℕ → ℝ := fun k => asymVhat M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set v2 : ℕ → ℝ := fun k => asymV2 M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set va : ℕ → ℝ := fun k => asymVa M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set qa : ℕ → ℝ := fun k => asymQa M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set q0 : ℕ → ℝ := fun k => asymQ0 M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set That : ℕ → ℝ := fun k => asymThat M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set barx : ℕ → ℝ := fun k => asymBarX M (fun _ => rL k) (fun _ => rH k) u (ns k)
  set An : ℕ → ℝ := fun k => asymAn M (fun _ => rL k) (fun _ => rH k) (ns k)
  set δn : ℕ → ℝ := fun k => asymDelta M (fun _ => rL k) (fun _ => rH k) (ns k)
  have hW_ev : ∀ᶠ k in atTop, asymW M (fun _ => rL k) (fun _ => rH k) (ns k) = w k := by
    filter_upwards [hdom] with k hk
    exact duopoly_asymW_eq M hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.2.1 hk.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2
  have hAn_eq_ev : ∀ᶠ k in atTop, An k = br_Ah M (w k) := by
    filter_upwards [hW_ev] with k hwk; dsimp only [An]; unfold asymAn asymQw br_Ah; rw [hwk]; ring
  have hγ := duopoly_tau_gammaN_tendsto M hns haH hrH1 hu hw_lim hdom
  have hv0 := duopoly_tau_v0 M hns haH hrH1 hτ0 hτ1 hu huγ_pos huγ_lt hfeas hrH_lim hw_lim hdom hα_lim
  have hco := duopoly_tau_coords M hns haH hrH1 hτ0 hτ1 hu huγ_pos huγ_lt hfeas hrH_lim hw_lim hdom hα_lim
  have hF_w : Tendsto (fun k => M.F (w k)) atTop (nhds (M.F rH_lim)) :=
    (M.F_continuousOn.continuousAt (Icc_mem_nhds haH hrH1)).tendsto.comp hw_lim
  have hqw_lim : Tendsto (fun k => asymQw M (fun _ => rL k) (fun _ => rH k) (ns k))
      atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    refine ((tendsto_const_nhds.sub hF_w).div_const 2).congr' ?_
    filter_upwards [hW_ev] with k hk; unfold asymQw; rw [hk]
  have hAn_lim : Tendsto An atTop (nhds (1 - (1 - M.F rH_lim) / 2)) := tendsto_const_nhds.sub hqw_lim
  have hAnH_pos : 0 < 1 - (1 - M.F rH_lim) / 2 := by linarith
  have hAn_half : ∀ᶠ k in atTop, (1 / 2 : ℝ) < An k :=
    hAn_lim.eventually (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) < 1 - (1 - M.F rH_lim) / 2))
  have hδ_lim : Tendsto δn atTop (nhds 0) := hAn_lim.div_atTop (tendsto_natCast_atTop_atTop.comp hns)
  have hqa_lim : Tendsto qa atTop (nhds ((1 - M.F rH_lim) / 2)) := by
    dsimp only [qa]; unfold asymQa; have h := hqw_lim.sub (hδ_lim.const_mul u); simpa using h
  -- Power ratios
  have h1T_pow : Tendsto (fun k => (1 - That k) ^ (ns k) / An k ^ (ns k)) atTop (nhds (Real.exp (-u))) := by
    refine ((Real.tendsto_one_add_div_pow_exp (-u)).comp hns).congr' ?_
    filter_upwards [hdom, hAn_half] with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
        1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
    simp only [Function.comp_apply]; rw [← div_pow]; congr 1
    dsimp only [That, An]; unfold asymThat asymDelta; field_simp [hnR, hAn_pos.ne']; rw [hAn_def]; ring
  have h1a_pow : Tendsto (fun k => (1 - qa k) ^ (ns k) / An k ^ (ns k)) atTop (nhds (Real.exp u)) := by
    refine ((Real.tendsto_one_add_div_pow_exp u).comp hns).congr' ?_
    filter_upwards [hdom, hAn_half] with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
        1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
    simp only [Function.comp_apply]; rw [← div_pow]; congr 1
    dsimp only [qa, An]; unfold asymQa asymDelta; field_simp [hnR, hAn_pos.ne']; rw [hAn_def]; ring
  have h1q0_pow : Tendsto (fun k => (1 - q0 k) ^ (ns k) / An k ^ (ns k)) atTop (nhds (Real.exp (-br_gamma u))) := by
    refine (duopoly_exp_pow_subseq hns hγ.2.neg).1.congr' ?_
    filter_upwards [hdom, hAn_half] with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
        1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
    rw [← div_pow]; congr 1
    dsimp only [q0, An]; unfold asymGammaN asymDelta; field_simp [hnR, hAn_pos.ne']; rw [hAn_def]; ring
  have hbarx_lim : Tendsto (fun k => barx k / An k ^ (ns k - 1)) atTop (nhds (Real.exp (-br_gamma u))) := by
    refine (duopoly_exp_pow_subseq hns hγ.2.neg).2.congr' ?_
    filter_upwards [hdom, hγ.1, hAn_half] with k hk hγk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hAn_def : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) =
        1 - asymQw M (fun _ => rL k) (fun _ => rH k) (ns k) := rfl
    dsimp only [barx, An]; rw [← hγk.2.2.2.2.1, ← div_pow]; congr 1
    unfold asymGammaN asymDelta; field_simp [hnR, hAn_pos.ne']; rw [hAn_def]; ring
  -- Limits of the 13 summands of `br_asymRevGain_eq` divided by `An^n`:
  have hL1 : Tendsto (fun k => (vh k - rH k) * (1 - That k) ^ (ns k) / An k ^ (ns k)) atTop (nhds 0) := by
    have h := (hv0.2.2.1.sub hrH_lim).mul h1T_pow; rw [sub_self, zero_mul] at h
    exact h.congr (fun k => by ring)
  have hL2 : Tendsto (fun k => (rH k - va k) * (1 - qa k) ^ (ns k) / An k ^ (ns k)) atTop (nhds 0) := by
    have h := (hrH_lim.sub hco.2.2.1).mul h1a_pow; rw [sub_self, zero_mul] at h
    exact h.congr (fun k => by ring)
  have hL3 : Tendsto (fun k => v0 k * (1 - That k) ^ (ns k) / An k ^ (ns k)) atTop (nhds (rH_lim * Real.exp (-u))) :=
    (hv0.2.1.mul h1T_pow).congr (fun k => by ring)
  have hL4 : Tendsto (fun k => v0 k * ((1 - That k) ^ (ns k) - (q0 k + M.F (v0 k)) ^ (ns k)) / An k ^ (ns k))
      atTop (nhds (rH_lim * ((τ - u - br_gamma u) * Real.exp (-br_gamma u)))) :=
    (hv0.2.1.mul hv0.2.2.2.2).congr (fun k => by ring)
  -- Term 5: `rL k * α_k^(ns k) → rH_lim * (1 - τ)` (works for BOTH `τ = 1` and `τ < 1`!)
  have hL5 : Tendsto (fun k => rL k * ((1 - M.F (w k)) / 2 + M.F (rL k)) ^ (ns k) / An k ^ (ns k))
      atTop (nhds (rH_lim * (1 - τ))) := by
    by_cases hτ_eq1 : τ = 1
    · rw [hτ_eq1, sub_self] at hα_lim ⊢
      rw [mul_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα_lim ?_ ?_
      · filter_upwards [hdom, hAn_eq_ev] with k hk hAne
        have hApos := br_Ah_pos M (le_trans M.ha0 (lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le) hk.2.2.2.2.2.1.2.le
        have hFw := (M.F_mem_Icc ⟨(lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le, hk.2.2.2.2.2.1.2.le⟩).2
        have hFr := (br_F_mem_Icc_zero_one M ⟨hk.2.1, (lt_trans hk.2.2.1 hk.2.2.2.1).le⟩).1
        rw [hAne]; exact div_nonneg (mul_nonneg hk.2.1 (pow_nonneg (by linarith) _)) (pow_pos hApos _).le
      · filter_upwards [hdom, hAn_eq_ev] with k hk hAne
        have hApos := br_Ah_pos M (le_trans M.ha0 (lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le) hk.2.2.2.2.2.1.2.le
        have hFw := (M.F_mem_Icc ⟨(lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le, hk.2.2.2.2.2.1.2.le⟩).2
        have hFr := (br_F_mem_Icc_zero_one M ⟨hk.2.1, (lt_trans hk.2.2.1 hk.2.2.2.1).le⟩).1
        rw [hAne, mul_div_assoc, ← div_pow]
        have hnn : 0 ≤ (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k) :=
          pow_nonneg (div_nonneg (by linarith) hApos.le) _
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (lt_trans hk.2.2.1 hk.2.2.2.1).le hnn
    · have h1τ : 0 < 1 - τ := sub_pos.mpr (lt_of_le_of_ne hτ1 hτ_eq1)
      have hα_to1 : Tendsto (fun k => ((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) atTop (nhds 1) := by
        rw [Metric.tendsto_nhds]; intro δ hδ
        have hδ' : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
        have hpow_0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith [min_le_right δ (1 / 2)])
          (by linarith : 1 - min δ (1 / 2) < 1)).comp hns
        filter_upwards [hdom, hα_lim.eventually (Ioi_mem_nhds (by linarith : (1 - τ) / 2 < 1 - τ)),
          hpow_0.eventually (Iio_mem_nhds (half_pos h1τ))] with k hk hgt hlt
        set α := ((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)
        have hwa : M.a < w k := lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1
        have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) hk.2.2.2.2.2.1.2.le
        have hα_nn : 0 ≤ α := div_nonneg (by linarith [(M.F_mem_Icc ⟨hwa.le, hk.2.2.2.2.2.1.2.le⟩).2,
          (br_F_mem_Icc_zero_one M ⟨hk.2.1, (lt_trans hk.2.2.1 hk.2.2.2.1).le⟩).1]) hApos.le
        have hα_le1 : α ≤ 1 := (div_le_one hApos).mpr (by
          have := br_F_monotoneOn_zero_one M ⟨hk.2.1, (lt_trans hk.2.2.1 hk.2.2.2.1).le⟩
            ⟨le_trans M.ha0 hwa.le, hk.2.2.2.2.2.1.2.le⟩ (lt_trans hk.2.2.1 hk.2.2.2.2.2.1.1).le
          unfold br_Ah; linarith)
        have hα_gt : 1 - min δ (1 / 2) < α := by
          by_contra hle; push Not at hle
          have := pow_le_pow_left₀ hα_nn hle (ns k); simp only [Function.comp_apply] at hlt; linarith
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [min_le_left δ (1 / 2)], by linarith⟩
      have hFrL_lim : Tendsto (fun k => M.F (rL k)) atTop (nhds (M.F rH_lim)) := by
        have hA_w_lim : Tendsto (fun k => br_Ah M (w k)) atTop (nhds (1 - (1 - M.F rH_lim) / 2)) := by
          refine hAn_lim.congr' ?_; filter_upwards [hAn_eq_ev] with k h; exact h
        have hprod := (hα_to1.mul hA_w_lim).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hF_w).div_const 2)
        have hval : 1 * (1 - (1 - M.F rH_lim) / 2) - (1 - M.F rH_lim) / 2 = M.F rH_lim := by ring
        rw [hval] at hprod
        refine hprod.congr' ?_
        filter_upwards [hdom] with k hk
        have hApos := br_Ah_pos M (le_trans M.ha0 (lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le) hk.2.2.2.2.2.1.2.le
        field_simp [hApos.ne']; ring
      have hrL_lim : Tendsto rL atTop (nhds rH_lim) := by
        have hinv := (M.invF_continuousOn.continuousAt (Icc_mem_nhds hFH_pos hFH_lt1)).tendsto.comp hFrL_lim
        rw [M.invF_F ⟨haH.le, hrH1.le⟩] at hinv
        refine hinv.congr' ?_
        filter_upwards [hdom, hFrL_lim.eventually (Ioi_mem_nhds hFH_pos)] with k hk hFp
        have hrL_gt_a : M.a < rL k := by
          by_contra hle; push Not at hle; rw [M.hF_below _ hle] at hFp; linarith
        exact M.invF_F ⟨hrL_gt_a.le, (lt_trans hk.2.2.1 hk.2.2.2.1).le⟩
      refine (hrL_lim.mul hα_lim).congr' ?_
      filter_upwards [hAn_eq_ev] with k hAne; rw [hAne, div_pow]; ring
  -- Terms 6, 7, 8: error blocks → 0 via `duopoly_tau_err_blocks`!
  obtain ⟨hL6, hL7, hL8⟩ := duopoly_tau_err_blocks M hns haH hrH1 hτ0 hτ1 hu huγ_pos huγ_lt hfeas
    hrH_lim hw_lim hdom hα_lim hqw_lim hAn_lim h1T_pow h1a_pow
  -- Terms 9..13
  have hL9 : Tendsto (fun k => ((ns k : ℝ) * (w k - rH k) * An k ^ (ns k - 1) * ((1 - qa k) - An k)) / An k ^ (ns k))
      atTop (nhds 0) := by
    have h := (hw_lim.sub hrH_lim).const_mul u; rw [sub_self, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hdom, hAn_half] with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < An k := by linarith
    have hpow : An k ^ (ns k) = An k ^ (ns k - 1) * An k := by rw [← pow_succ, Nat.sub_add_cancel (by have := hk.1; omega)]
    have hdiff : (1 - qa k) - An k = u * (An k / (ns k : ℝ)) := by
      dsimp only [qa, An]; unfold asymQa asymDelta asymAn; ring
    rw [hdiff, hpow]; field_simp [hnR, hAn_pos.ne', (pow_pos hAn_pos (ns k - 1)).ne']
  have hL10 : Tendsto (fun k => ((ns k : ℝ) * qa k * (v2 k - rH k) * barx k) / An k ^ (ns k))
      atTop (nhds (((1 - M.F rH_lim) / (2 * M.f rH_lim)) * ((τ + u - br_gamma u) * Real.exp (-br_gamma u)))) := by
    have h := (hqa_lim.mul hco.2.2.2).mul hbarx_lim
    have hval : (1 - M.F rH_lim) / 2 * ((τ + u - br_gamma u) / M.f rH_lim) * Real.exp (-br_gamma u) =
        ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * ((τ + u - br_gamma u) * Real.exp (-br_gamma u)) := by ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [hdom, hAn_half] with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hpow : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k) =
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k - 1) * asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by have := hk.1; omega)]
    dsimp only [δn, An]; unfold asymDelta; rw [hpow]
    field_simp [hnR, hAn_pos.ne', (pow_pos hAn_pos (ns k - 1)).ne']
    ring
  have hL11 : Tendsto (fun k => ((ns k : ℝ) * qa k * (w k - rH k) * An k ^ (ns k - 1)) / An k ^ (ns k))
      atTop (nhds (((1 - M.F rH_lim) / (2 * M.f rH_lim)) * τ)) := by
    have h := hqa_lim.mul hv0.2.2.2.1
    have hval : (1 - M.F rH_lim) / 2 * (τ / M.f rH_lim) = ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * τ := by ring
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [hdom, hAn_half] with k hk hAn5
    have hnR : (ns k : ℝ) ≠ 0 := by have := hk.1; positivity
    have hAn_pos : 0 < asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by linarith
    have hpow : asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k) =
        asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) ^ (ns k - 1) * asymAn M (fun _ => rL k) (fun _ => rH k) (ns k) := by
      rw [← pow_succ, Nat.sub_add_cancel (by have := hk.1; omega)]
    dsimp only [δn, An]; unfold asymDelta; rw [hpow]
    field_simp [hnR, hAn_pos.ne', (pow_pos hAn_pos (ns k - 1)).ne']
  have hL12 : Tendsto (fun k => ((ns k : ℝ) * qa k * ∫ t in v2 k..va k, (qa k + M.F t) ^ (ns k - 1)) / An k ^ (ns k))
      atTop (nhds (((1 - M.F rH_lim) / (2 * M.f rH_lim)) * (Real.exp u - Real.exp (-br_gamma u)))) := by
    have hint := duopoly_pow_int_subseq M hns (lam := 1) (A_lim := 1 - (1 - M.F rH_lim) / 2)
      (L := Real.exp u - Real.exp (-br_gamma u)) zero_lt_one haH hrH1 hAnH_pos hco.2.1 hco.2.2.1 hAn_lim
      (c_seq := qa)
      (by
        filter_upwards [hγ.1, hco.1] with k hγk hck
        have hq0_lt : q0 k < 1 / 2 := lt_trans hγk.2.2.1 hγk.2.2.2.1
        have hFv2 : M.F (v2 k) = 1 - (qa k + q0 k) := hck.2.2.2.2.2.2.2.2.2.1
        exact ⟨by linarith [M.ha0, hck.1, hck.2.1, hck.2.2.1, hck.2.2.2.1, hck.2.2.2.2.1],
          (lt_trans hck.2.2.2.2.2.1 hck.2.2.2.2.2.2.1).le, hck.2.2.2.2.2.2.2.1,
          by rw [one_mul, hFv2]; linarith only [hq0_lt]⟩)
      (by
        refine (h1a_pow.sub h1q0_pow).congr' ?_
        filter_upwards [hco.1] with k hck
        have hFva : M.F (va k) = 1 - 2 * qa k := hck.2.2.2.2.2.2.2.2.1
        have hFv2 : M.F (v2 k) = 1 - (qa k + q0 k) := hck.2.2.2.2.2.2.2.2.2.1
        rw [one_mul, one_mul, hFva, hFv2, show qa k + (1 - 2 * qa k) = 1 - qa k by ring,
          show qa k + (1 - (qa k + q0 k)) = 1 - q0 k by ring, sub_div])
    have h := hqa_lim.mul hint
    have hval : (1 - M.F rH_lim) / 2 * ((Real.exp u - Real.exp (-br_gamma u)) / (1 * M.f rH_lim)) =
        ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * (Real.exp u - Real.exp (-br_gamma u)) := by ring
    rw [hval] at h
    exact h.congr (fun k => by simp only [one_mul]; ring)
  have hL13 : Tendsto (fun k => ((ns k : ℝ) * qa k * ∫ t in w k..va k, br_Ah M t ^ (ns k - 1)) / An k ^ (ns k))
      atTop (nhds (((1 - M.F rH_lim) / (2 * M.f rH_lim)) * (2 * (Real.exp u - 1)))) := by
    have hint := duopoly_pow_int_subseq M hns (lam := 1 / 2) (A_lim := 1 - (1 - M.F rH_lim) / 2)
      (L := Real.exp u - 1) (by norm_num) haH hrH1 hAnH_pos hw_lim hco.2.2.1 hAn_lim
      (c_seq := fun _ => (1 / 2 : ℝ))
      (by
        filter_upwards [hdom, hco.1] with k hk hck
        have hwa : M.a < w k := lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1
        exact ⟨lt_of_le_of_lt M.ha0 hwa, (lt_trans hck.2.2.2.2.1 (lt_trans hck.2.2.2.2.2.1 hck.2.2.2.2.2.2.1)).le,
          hck.2.2.2.2.2.2.2.1, by linarith [(M.F_mem_Icc (v := w k) ⟨hwa.le, hk.2.2.2.2.2.1.2.le⟩).1]⟩)
      (by
        refine (h1a_pow.sub (tendsto_const_nhds (x := (1 : ℝ)))).congr' ?_
        filter_upwards [hco.1, hAn_eq_ev, hAn_half] with k hck hAne hAn5
        have hFva : M.F (va k) = 1 - 2 * qa k := hck.2.2.2.2.2.2.2.2.1
        have h1 : (1 / 2 : ℝ) + (1 / 2) * M.F (va k) = 1 - qa k := by rw [hFva]; ring
        have h2 : (1 / 2 : ℝ) + (1 / 2) * M.F (w k) = An k := by rw [hAne]; unfold br_Ah; ring
        rw [h1, h2, sub_div, div_self (pow_pos (by linarith : 0 < An k) _).ne'])
    have h := hqa_lim.mul hint
    have hval : (1 - M.F rH_lim) / 2 * ((Real.exp u - 1) / (1 / 2 * M.f rH_lim)) =
        ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * (2 * (Real.exp u - 1)) := by field_simp [hfH.ne']
    rw [hval] at h
    refine h.congr (fun k => ?_)
    have hAh : ∀ t, (1 / 2 : ℝ) + (1 / 2) * M.F t = br_Ah M t := fun t => by unfold br_Ah; ring
    simp_rw [hAh]; ring
  -- Assemble all 13 terms!
  have hsum := (((((((((((hL1.add hL2).sub hL3).add hL4).add hL5).add hL6).sub hL7).add hL8).add hL9).sub hL10).add hL11).sub hL12).add hL13
  have hlim_eq : (((((((((((0 + 0) - rH_lim * Real.exp (-u)) +
      rH_lim * ((τ - u - br_gamma u) * Real.exp (-br_gamma u))) + rH_lim * (1 - τ)) + 0) - 0) + 0) + 0) -
      ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * ((τ + u - br_gamma u) * Real.exp (-br_gamma u))) +
      ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * τ) -
      ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * (Real.exp u - Real.exp (-br_gamma u))) +
      ((1 - M.F rH_lim) / (2 * M.f rH_lim)) * (2 * (Real.exp u - 1)) =
      rH_lim * ((τ - u - br_gamma u) * Real.exp (-br_gamma u) - Real.exp (-u) + (1 - τ)) +
      ((1 - M.F rH_lim) / (2 * M.f rH_lim)) *
        ((br_gamma u + 1 - τ - u) * Real.exp (-br_gamma u) + Real.exp u - (2 - τ)) := by ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [hdom, hW_ev, hAn_eq_ev, hγ.1, hco.1] with k hk hwk hAne hγk hck
  have hbal_w : ∫ v in rL k..asymW M (fun _ => rL k) (fun _ => rH k) (ns k),
      ((1 - M.F (asymW M (fun _ => rL k) (fun _ => rH k) (ns k))) / 2 + M.F v) ^ (ns k - 1) =
      (asymW M (fun _ => rL k) (fun _ => rH k) (ns k) - rH k) *
        br_Ah M (asymW M (fun _ => rL k) (fun _ => rH k) (ns k)) ^ (ns k - 1) := by
    rw [hwk]; have := hk.2.2.2.2.2.2; unfold br_cutoffPhi at this; linarith
  have hgain := br_asymRevGain_eq M hm hk.1 hk.2.1 hk.2.2.1 hck.1 hck.2.1 hck.2.2.1
    (by rw [hwk]; exact hck.2.2.2.1) (by rw [hwk]; exact hck.2.2.2.2.1)
    hck.2.2.2.2.2.1 hck.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.1
    (lt_trans hγk.2.1 hγk.2.2.1) hck.2.2.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.2.2.1
    hck.2.2.2.2.2.2.2.2.2.2.1 hγk.2.2.2.2.1 hbal_w hck.2.2.2.2.2.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at hgain ⊢
  rw [← hAne, ← hwk, hgain]
  ring

/-- Along any subsequence `ns k → ∞` with `rH k → rH_lim ∈ (M.a, 1)`, `w k → rH_lim`,
`α_k^(ns k) → 1 - τ` (`τ ∈ (0, 1]`), and balanced boundary condition `τ * (1 - F rH_lim)/(2 f rH_lim) = rH_lim`,
seller 0's `O(1/n)` straddling-pool deviation strictly profits eventually! -/
private lemma duopoly_tau_pool_fails (M : Market) (hm : M.m = 2) {ns : ℕ → ℕ} (hns : Tendsto ns atTop atTop)
    {rL rH w : ℕ → ℝ} {rH_lim τ : ℝ} (haH : M.a < rH_lim) (hrH1 : rH_lim < 1)
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hbal_τ : τ * ((1 - M.F rH_lim) / (2 * M.f rH_lim)) = rH_lim)
    (hrH_lim : Tendsto rH atTop (nhds rH_lim)) (hw_lim : Tendsto w atTop (nhds rH_lim))
    (hdom : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL k ∧ rL k < rH k ∧ rH k < 1 ∧
      M.a < rH k ∧ w k ∈ Ioo (rH k) 1 ∧ br_cutoffPhi M (rL k) (rH k) (ns k) (w k) = 0)
    (hα_lim : Tendsto (fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (ns k))
      atTop (nhds (1 - τ))) :
    ∃ k, ∃ (h0 : 0 ≤ rL k) (h1 : rL k ≤ 1) (h2 : 0 ≤ rH k) (h3 : rH k ≤ 1),
      HasProfitableDeviation (M.br_atN (ns k))
        (duopolySPAProfile (M.br_atN (ns k)) (rL k) (rH k) h0 h1 h2 h3) := by
  have hrH0 : 0 < rH_lim := lt_of_le_of_lt M.ha0 haH
  obtain ⟨u, hu_in, huγ_pos, huγ_lt, hfeas, hgain_pos⟩ := duopoly_exists_tau_u M hrH0 hτ0 hτ1
  have hγ := duopoly_tau_gammaN_tendsto M hns haH hrH1 hu_in.1 hw_lim hdom
  have hco := duopoly_tau_coords M hns haH hrH1 hτ0 hτ1 hu_in.1 huγ_pos huγ_lt hfeas hrH_lim hw_lim hdom hα_lim
  have hrev := duopoly_tau_rev_limit M hm hns haH hrH1 hτ0 hτ1 hu_in.1 huγ_pos huγ_lt hfeas hrH_lim hw_lim hdom hα_lim
  have hquot : (1 - M.F rH_lim) / (2 * M.f rH_lim) = rH_lim / τ := by
    rw [eq_div_iff hτ0.ne', mul_comm]; exact hbal_τ
  rw [hquot] at hrev
  have hev : ∀ᶠ k in atTop, ∃ (h0 : 0 ≤ rL k) (h1 : rL k ≤ 1) (h2 : 0 ≤ rH k) (h3 : rH k ≤ 1),
      HasProfitableDeviation (M.br_atN (ns k))
        (duopolySPAProfile (M.br_atN (ns k)) (rL k) (rH k) h0 h1 h2 h3) := by
    filter_upwards [hdom, hγ.1, hco.1, hrev.eventually (Ioi_mem_nhds hgain_pos)] with k hk hγk hck hpos
    have h0 : 0 ≤ rL k := hk.2.1
    have h1 : rL k ≤ 1 := (lt_trans hk.2.2.1 hk.2.2.2.1).le
    have h2 : 0 ≤ rH k := (lt_of_le_of_lt h0 hk.2.2.1).le
    have h3 : rH k ≤ 1 := hk.2.2.2.1.le
    refine ⟨h0, h1, h2, h3, ?_⟩
    set Mn := M.br_atN (ns k)
    have hSR_base := duopoly_base_isSR_interior M hm hk.1 h0 hk.2.2.1 hk.2.2.2.1
      hk.2.2.2.2.2.1.1 (lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1) hk.2.2.2.2.2.1.2 hk.2.2.2.2.2.2
    have hSR_dev := duopoly_tau_dev_isSR M hm hk.1 hγk.1 hγk.2.1 hγk.2.2.1 hγk.2.2.2.1 hγk.2.2.2.2.1
      hck.1 hck.2.1 hck.2.2.1 (lt_trans hck.2.2.2.1 hck.2.2.2.2.1) hck.2.2.2.2.2.1 hck.2.2.2.2.2.2.1
      hck.2.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.2.2.2.1
      hck.2.2.2.2.2.2.2.2.2.2.2.1 hck.2.2.2.2.2.2.2.2.2.2.2.2
    have hprof_eq : (fun j => if j = seller0 Mn then asymDevMech M (fun _ => rL k) (fun _ => rH k) u (ns k)
        else duopolySPAProfile Mn (rL k) (rH k) h0 h1 h2 h3 j) =
        fun j => if j = seller0 Mn then asymDevMech M (fun _ => rL k) (fun _ => rH k) u (ns k) else br_spa (rH k) := by
      funext j; unfold duopolySPAProfile; split_ifs with hj
      · rfl
      · exact (br_spa_eq h2 h3).symm
    have hApos := br_Ah_pos M (le_trans M.ha0 (lt_trans hk.2.2.2.2.1 hk.2.2.2.2.2.1.1).le) hk.2.2.2.2.2.1.2.le
    have hgain : 0 < sellerRev Mn (asymDevMech M (fun _ => rL k) (fun _ => rH k) u (ns k))
        (asymDevVisit Mn (fun _ => rL k) (fun _ => rH k) u (ns k)) (seller0 Mn) -
        sellerRev Mn (br_spa (rL k)) (asymBaseVisit Mn (w k)) (seller0 Mn) :=
      (div_pos_iff_of_pos_right (pow_pos hApos _)).mp hpos
    refine ⟨seller0 Mn, asymDevMech M (fun _ => rL k) (fun _ => rH k) u (ns k),
      asymBaseVisit Mn (w k), asymDevVisit Mn (fun _ => rL k) (fun _ => rH k) u (ns k),
      hSR_base, by rwa [hprof_eq], ?_⟩
    have hAt : duopolySPAProfile Mn (rL k) (rH k) h0 h1 h2 h3 (seller0 Mn) = br_spa (rL k) := by
      unfold duopolySPAProfile; rw [ite_eq_left rfl]; exact (br_spa_eq h0 h1).symm
    rw [hAt]; linarith
  exact hev.exists

/-- **Theorem S1.4 (`thm_duopoly_compact`) — Large-`n` Duopoly SPA Impossibility on Every Compact `[a + δ, 1]`**:
Under Assumption 1 alone (`M.m = 2`), for every `δ > 0`, there exists `N₁` such that for all `n ≥ N₁`
and EVERY `0 ≤ rL ≤ rH ≤ 1` with `M.a + δ ≤ rH`, the pure-SPA duopoly profile `(SPA(rL), SPA(rH))`
admits a strictly profitable unilateral deviation in `HierarchicalMech` (`HasProfitableDeviation`). -/
theorem thm_duopoly_compact (M : Market) (hm : M.m = 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, ∀ (rL rH : ℝ) (hrL0 : 0 ≤ rL) (hrLH : rL ≤ rH) (hrH1 : rH ≤ 1),
      M.a + δ ≤ rH →
      HasProfitableDeviation (M.br_atN n)
        (duopolySPAProfile (M.br_atN n) rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1) := by
  by_contra hneg
  push Not at hneg
  have hex_k : ∀ k : ℕ, ∃ n ≥ max k 3, ∃ rL rH : ℝ, ∃ (hrL0 : 0 ≤ rL) (hrLH : rL ≤ rH) (hrH1 : rH ≤ 1),
      M.a + δ ≤ rH ∧ ¬ HasProfitableDeviation (M.br_atN n)
        (duopolySPAProfile (M.br_atN n) rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1) :=
    fun k => hneg (max k 3)
  choose n hn rL rH hrL0 hrLH hrH1 hrH_δ hnoDev using hex_k
  obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
  obtain ⟨v_max, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr M.ha1.le) M.hf_cont
  -- Every counterexample has `rL k < rH k < 1` and an interior cutoff `w k ∈ (rH k, 1)`!
  have hcut_all : ∀ k, rL k < rH k ∧ rH k < 1 ∧ ∃ w ∈ Ioo (rH k) 1, br_cutoffPhi M (rL k) (rH k) (n k) w = 0 ∧
      w - rH k ≤ M.a * ((1 - M.F (rH k)) / (1 + M.F (rH k))) ^ (n k - 1) + 1 / ((n k : ℝ) * fmin) := by
    intro k
    have hn2 : 2 ≤ n k := le_trans (by omega : 2 ≤ max k 3) (hn k)
    have haH : M.a < rH k := by linarith [hrH_δ k]
    have hrLt : rL k < rH k := by
      refine lt_of_le_of_ne (hrLH k) ?_
      intro heq
      have hfail := duopoly_eq_reserves_fails M hm hn2 (lt_of_le_of_lt M.ha0 haH) haH.le (hrH1 k)
      have hprof : duopolySPAProfile (M.br_atN (n k)) (rL k) (rH k) (hrL0 k)
          (le_trans (hrLH k) (hrH1 k)) (le_trans (hrL0 k) (hrLH k)) (hrH1 k) =
          duopolySPAProfile (M.br_atN (n k)) (rH k) (rH k) (lt_of_le_of_lt M.ha0 haH).le (hrH1 k)
            (lt_of_le_of_lt M.ha0 haH).le (hrH1 k) := by
        funext j; unfold duopolySPAProfile; split_ifs <;> simp [heq]
      have hno := hnoDev k; rw [hprof] at hno; exact hno hfail
    rcases duopoly_exists_cutoff_or_dev M hm hn2 (hrL0 k) hrLt haH (hrH1 k) hfmin hf_lo with hdev | ⟨hrH_lt1, w, hw, hphi, hbd, _⟩
    · exact absurd hdev (hnoDev k)
    · exact ⟨hrLt, hrH_lt1, w, hw, hphi, hbd⟩
  choose hLt hH1 w hw_oo hw_phi hw_bd using hcut_all
  -- Bound `M.a + δ ≤ 1` (since `M.a + δ ≤ rH 0 < 1`)
  have hδ1 : M.a + δ < 1 := lt_of_le_of_lt (hrH_δ 0) (hH1 0)
  -- Subsequence 1: `rH (φ₁ k) → rH_lim ∈ [M.a + δ, 1]`
  obtain ⟨rH_lim, hrH_lim_mem, φ₁, hφ₁_mono, hrH_sub1⟩ :=
    isCompact_Icc.tendsto_subseq (fun k => ⟨hrH_δ k, hrH1 k⟩ : ∀ k, rH k ∈ Icc (M.a + δ) 1)
  -- Subsequence 2: `α_k ^ (n k) → a_lim ∈ [0, 1]`
  let αseq : ℕ → ℝ := fun k => (((1 - M.F (w k)) / 2 + M.F (rL k)) / br_Ah M (w k)) ^ (n k)
  have hα_in : ∀ k, αseq (φ₁ k) ∈ Icc (0 : ℝ) 1 := by
    intro k; set j := φ₁ k
    have hwa : M.a < w j := lt_trans (by linarith [hrH_δ j]) (hw_oo j).1
    have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) (hw_oo j).2.le
    have hrat_nn : 0 ≤ ((1 - M.F (w j)) / 2 + M.F (rL j)) / br_Ah M (w j) := div_nonneg (by
      linarith [(M.F_mem_Icc ⟨hwa.le, (hw_oo j).2.le⟩).2,
        (br_F_mem_Icc_zero_one M ⟨hrL0 j, (lt_trans (hLt j) (hH1 j)).le⟩).1]) hApos.le
    have hrat_le1 : ((1 - M.F (w j)) / 2 + M.F (rL j)) / br_Ah M (w j) ≤ 1 := (div_le_one hApos).mpr (by
      have := br_F_monotoneOn_zero_one M ⟨hrL0 j, (lt_trans (hLt j) (hH1 j)).le⟩
        ⟨le_trans M.ha0 hwa.le, (hw_oo j).2.le⟩ (lt_trans (hLt j) (hw_oo j).1).le
      unfold br_Ah; linarith)
    exact ⟨pow_nonneg hrat_nn _, pow_le_one₀ hrat_nn hrat_le1⟩
  obtain ⟨a_lim, ha_lim_mem, φ₂, hφ₂_mono, hα_sub⟩ := isCompact_Icc.tendsto_subseq hα_in
  set φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  set ns : ℕ → ℕ := n ∘ φ
  have hns : Tendsto ns atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => ?_⟩
    exact le_trans hk (le_trans (hφ_mono.id_le k) (le_trans (le_max_left _ _) (hn (φ k))))
  have hrH_lim : Tendsto (fun k => rH (φ k)) atTop (nhds rH_lim) := hrH_sub1.comp hφ₂_mono.tendsto_atTop
  -- Uniform decay `w (φ k) - rH (φ k) → 0`, hence `w (φ k) → rH_lim`!
  have hFδ_pos : 0 < M.F (M.a + δ) := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨by linarith, hδ1.le⟩ (by linarith)
  have hFδ_le1 : M.F (M.a + δ) ≤ 1 := (M.F_mem_Icc ⟨by linarith, hδ1.le⟩).2
  set ρδ : ℝ := (1 - M.F (M.a + δ)) / (1 + M.F (M.a + δ))
  have hρδ_nn : 0 ≤ ρδ := div_nonneg (by linarith) (by linarith)
  have hρδ_lt1 : ρδ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hw_gap0 : Tendsto (fun k => w (φ k) - rH (φ k)) atTop (nhds 0) := by
    have hhi : Tendsto (fun k => M.a * ρδ ^ (ns k - 1) + 1 / ((ns k : ℝ) * fmin)) atTop (nhds 0) := by
      have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρδ_nn hρδ_lt1).comp (tendsto_sub_atTop_nat 1)).comp hns |>.const_mul M.a
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop ((tendsto_natCast_atTop_atTop.comp hns).atTop_mul_const hfmin)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Eventually.of_forall fun k => sub_nonneg.mpr (hw_oo (φ k)).1.le)
      (Eventually.of_forall fun k => ?_)
    have hFge : M.F (M.a + δ) ≤ M.F (rH (φ k)) :=
      M.F_strictMonoOn.monotoneOn ⟨by linarith, hδ1.le⟩ ⟨by linarith [hrH_δ (φ k)], hrH1 (φ k)⟩ (hrH_δ (φ k))
    have hFr_le1 : M.F (rH (φ k)) ≤ 1 := (M.F_mem_Icc ⟨by linarith [hrH_δ (φ k)], hrH1 (φ k)⟩).2
    have hrat_le : (1 - M.F (rH (φ k))) / (1 + M.F (rH (φ k))) ≤ ρδ := by
      dsimp [ρδ]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have hpow_le := pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hrat_le (ns k - 1)
    have hbd_k := hw_bd (φ k)
    dsimp only [ns, Function.comp_apply] at hpow_le ⊢
    exact le_trans hbd_k (by nlinarith [M.ha0, hpow_le])
  have hw_lim : Tendsto (fun k => w (φ k)) atTop (nhds rH_lim) := by
    have h := hw_gap0.add hrH_lim; rw [zero_add] at h; exact h.congr (fun k => by ring)
  -- Case split on `rH_lim = 1` vs `rH_lim < 1`
  by_cases hrH_eq1 : rH_lim = 1
  · subst hrH_eq1
    have hFw_lim : Tendsto (fun k => M.F (w (φ k))) atTop (nhds 1) := by
      have h := (M.F_continuousOn.continuousWithinAt (right_mem_Icc.mpr M.ha1.le)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw_lim (Eventually.of_forall fun k =>
          ⟨by linarith [hrH_δ (φ k), (hw_oo (φ k)).1], (hw_oo (φ k)).2.le⟩))
      rwa [M.hF_1] at h
    have hqw_0 : Tendsto (fun k => (1 - M.F (w (φ k))) / 2) atTop (nhds 0) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hFw_lim).div_const 2
    have hAw_1 : Tendsto (fun k => br_Ah M (w (φ k))) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add hFw_lim |>.div_const 2
      norm_num at h; exact h.congr (fun k => by unfold br_Ah; ring)
    have htail_0 : Tendsto (fun k => ((ns k : ℝ) - 1) * M.a * ρδ ^ (ns k - 2)) atTop (nhds 0) := by
      have h1 := ((tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := ρδ) hρδ_nn hρδ_lt1).comp
        (tendsto_sub_atTop_nat 2)).comp hns
      have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρδ_nn hρδ_lt1).comp (tendsto_sub_atTop_nat 2)).comp hns
      have h3 := (h1.add h2).const_mul M.a; rw [add_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [hns.eventually (eventually_ge_atTop 2)] with k hk
      simp only [Function.comp_apply, pow_one, Nat.cast_sub hk]; ring
    have hqw_mul_0 : Tendsto (fun k => (1 / fmin + 1) * ((1 - M.F (w (φ k))) / 2)) atTop (nhds 0) := by
      simpa using hqw_0.const_mul (1 / fmin + 1)
    have hprod_ev : ∀ᶠ k in atTop,
        ((1 - M.F (w (φ k))) / 2) * duopolyJn M (rL (φ k)) (ns k) (w (φ k)) < rH (φ k) * br_Ah M (w (φ k)) := by
      filter_upwards [htail_0.eventually (Iio_mem_nhds zero_lt_one),
        hqw_mul_0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        (hrH_lim.mul hAw_1).eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 * 1))] with k ht hq hmul
      set j := φ k
      have hn3 : 3 ≤ n j := le_trans (le_max_right _ _) (hn j)
      have hwa : M.a < w j := lt_trans (by linarith [hrH_δ j]) (hw_oo j).1
      have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) (hw_oo j).2.le
      have hA_le1 := (br_Ah_bounds M (le_trans M.ha0 hwa.le) (hw_oo j).2.le).2
      set v_lo := max (rL j) M.a
      have hbd := duopoly_pow_ratio_bounds M (k := n j - 1) (by omega) (hrL0 j) (le_max_left _ _)
        (le_max_right _ _) (max_le (lt_trans (hLt j) (hw_oo j).1).le hwa.le) (hw_oo j).2.le
        hfmin (fun v hv => hf_lo v ⟨le_trans (le_max_right _ _) hv.1, le_trans hv.2 (hw_oo j).2.le⟩)
        (fun v hv => hf_max ⟨le_trans (le_max_right _ _) hv.1, le_trans hv.2 (hw_oo j).2.le⟩)
      have hn1c : ((n j - 1 : ℕ) : ℝ) = (n j : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn2c : n j - 1 - 1 = n j - 2 := by omega
      have hJ_hi : ((n j : ℝ) - 1) * ∫ v in v_lo..w j, (((1 - M.F (w j)) / 2 + M.F v) / br_Ah M (w j)) ^ (n j - 2) ≤
          1 / fmin := by
        have hrat_nn : 0 ≤ ((1 - M.F (w j)) / 2 + M.F v_lo) / br_Ah M (w j) := div_nonneg (by
          linarith [(M.F_mem_Icc ⟨hwa.le, (hw_oo j).2.le⟩).2,
            (br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 (le_max_right _ _), le_trans (max_le (lt_trans (hLt j) (hw_oo j).1).le hwa.le) (hw_oo j).2.le⟩).1]) hApos.le
        have h1 := hbd.2.1; rw [hn1c, hn2c] at h1
        have h2 : 1 - (((1 - M.F (w j)) / 2 + M.F v_lo) / br_Ah M (w j)) ^ (n j - 1) ≤ 1 := by
          linarith [pow_nonneg hrat_nn (n j - 1)]
        exact le_trans h1 (le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (div_nonneg hApos.le hfmin.le))
          (div_le_div_of_nonneg_right hA_le1 hfmin.le))
      have hJ_lo : ((n j : ℝ) - 1) * ∫ v in rL j..v_lo, (((1 - M.F (w j)) / 2 + M.F v) / br_Ah M (w j)) ^ (n j - 2) ≤ 1 := by
        by_cases hLa : M.a ≤ rL j
        · rw [show v_lo = rL j from max_eq_left hLa, intervalIntegral.integral_same, mul_zero]; norm_num
        · push Not at hLa
          rw [show v_lo = M.a from max_eq_right hLa.le]
          have h1Fw : (0 : ℝ) < 1 + M.F (w j) := by linarith [(M.F_mem_Icc ⟨hwa.le, (hw_oo j).2.le⟩).1]
          have hcon : ∫ v in rL j..M.a, (((1 - M.F (w j)) / 2 + M.F v) / br_Ah M (w j)) ^ (n j - 2) =
              (M.a - rL j) * ((1 - M.F (w j)) / (1 + M.F (w j))) ^ (n j - 2) := by
            rw [intervalIntegral_congr_Ioo hLa.le (g := fun _ => ((1 - M.F (w j)) / (1 + M.F (w j))) ^ (n j - 2)) (fun v hv => by
              rw [M.hF_below v hv.2.le]; congr 1; unfold br_Ah; field_simp [h1Fw.ne']; ring),
              intervalIntegral.integral_const, smul_eq_mul]
          rw [hcon]
          have hFw_ge : M.F (M.a + δ) ≤ M.F (w j) :=
            M.F_strictMonoOn.monotoneOn ⟨by linarith, hδ1.le⟩ ⟨hwa.le, (hw_oo j).2.le⟩ (by linarith [hrH_δ j, (hw_oo j).1])
          have hFw_le1 := (M.F_mem_Icc ⟨hwa.le, (hw_oo j).2.le⟩).2
          have hrat_le : (1 - M.F (w j)) / (1 + M.F (w j)) ≤ ρδ := by
            dsimp [ρδ]; rw [div_le_div_iff₀ h1Fw (by linarith)]; nlinarith
          have hpow_le := pow_le_pow_left₀ (div_nonneg (by linarith) h1Fw.le) hrat_le (n j - 2)
          have h3n : (3 : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn3
          have hn1_nn : (0 : ℝ) ≤ (n j : ℝ) - 1 := by linarith
          have hmul1 : ((n j : ℝ) - 1) * ((M.a - rL j) * ((1 - M.F (w j)) / (1 + M.F (w j))) ^ (n j - 2)) ≤
              ((n j : ℝ) - 1) * M.a * ρδ ^ (n j - 2) := by
            have := mul_le_mul (by linarith [hrL0 j] : M.a - rL j ≤ M.a) hpow_le
              (pow_nonneg (div_nonneg (by linarith) h1Fw.le) _) M.ha0
            nlinarith only [this, hn1_nn]
          dsimp only [ns, Function.comp_apply] at ht
          exact le_trans hmul1 ht.le
      have hJ_le : duopolyJn M (rL j) (n j) (w j) ≤ 1 / fmin + 1 := by
        unfold duopolyJn
        have hsp := hbd.2.2; rw [hn2c] at hsp
        rw [hsp, mul_add]; linarith only [hJ_lo, hJ_hi]
      have hqw_nn : 0 ≤ (1 - M.F (w j)) / 2 := by linarith [(M.F_mem_Icc ⟨hwa.le, (hw_oo j).2.le⟩).2]
      have hprod_le : ((1 - M.F (w j)) / 2) * duopolyJn M (rL j) (n j) (w j) ≤ (1 / fmin + 1) * ((1 - M.F (w j)) / 2) := by
        rw [mul_comm (1 / fmin + 1)]; exact mul_le_mul_of_nonneg_left hJ_le hqw_nn
      dsimp only [ns, Function.comp_apply]
      linarith only [hprod_le, hq, hmul]
    obtain ⟨k, hk⟩ := hprod_ev.exists
    set j := φ k
    have hn2 : 2 ≤ n j := le_trans (by omega : 2 ≤ max j 3) (hn j)
    have hdev := ((prop_dRH_exact M hm hn2 (hrL0 j) (hLt j) (hH1 j) (hw_oo j).1
      (lt_trans (by linarith [hrH_δ j]) (hw_oo j).1) (hw_oo j).2 (hw_phi j)).2.1 hk).2
    exact hnoDev j hdev
  · -- Case 2: `rH_lim < 1` (so `M.a < rH_lim < 1`)
    have haH_lim : M.a < rH_lim := by linarith [hrH_lim_mem.1]
    have hrH_lt1 : rH_lim < 1 := lt_of_le_of_ne hrH_lim_mem.2 hrH_eq1
    set τ : ℝ := 1 - a_lim
    have hτ_nn : 0 ≤ τ := sub_nonneg.mpr ha_lim_mem.2
    have hτ_le1 : τ ≤ 1 := by dsimp [τ]; linarith [ha_lim_mem.1]
    have hdom_sub : ∀ᶠ k in atTop, 2 ≤ ns k ∧ 0 ≤ rL (φ k) ∧ rL (φ k) < rH (φ k) ∧ rH (φ k) < 1 ∧
        M.a < rH (φ k) ∧ w (φ k) ∈ Ioo (rH (φ k)) 1 ∧ br_cutoffPhi M (rL (φ k)) (rH (φ k)) (ns k) (w (φ k)) = 0 :=
      Eventually.of_forall fun k =>
        ⟨le_trans (by omega : 2 ≤ max (φ k) 3) (hn (φ k)), hrL0 (φ k), hLt (φ k), hH1 (φ k),
          by linarith [hrH_δ (φ k)], hw_oo (φ k), hw_phi (φ k)⟩
    have hα_lim' : Tendsto (fun k => (((1 - M.F (w (φ k))) / 2 + M.F (rL (φ k))) / br_Ah M (w (φ k))) ^ (ns k))
        atTop (nhds (1 - τ)) := by rwa [show 1 - τ = a_lim by dsimp [τ]; ring]
    have hIJ := duopoly_IJ_limit_general M hns haH_lim hrH_lt1 hw_lim
      (by filter_upwards [hdom_sub] with k hk; exact ⟨hk.2.1, lt_trans hk.2.2.1 hk.2.2.2.2.2.1.1, hk.2.2.2.2.2.1.2⟩)
      hα_lim'
    have hFw_lim : Tendsto (fun k => M.F (w (φ k))) atTop (nhds (M.F rH_lim)) :=
      (M.F_continuousOn.continuousAt (Icc_mem_nhds haH_lim hrH_lt1)).tendsto.comp hw_lim
    have hnum_lim : Tendsto (fun k => ((1 - M.F (w (φ k))) / 2) * (duopolyJn M (rL (φ k)) (ns k) (w (φ k)) /
        br_Ah M (w (φ k))) - rH (φ k))
        atTop (nhds (τ * ((1 - M.F rH_lim) / (2 * M.f rH_lim)) - rH_lim)) := by
      have h := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hFw_lim).div_const 2).mul hIJ.2).sub hrH_lim
      convert h using 2; ring
    rcases lt_trichotomy (τ * ((1 - M.F rH_lim) / (2 * M.f rH_lim))) rH_lim with hlt | heq | hgt
    · obtain ⟨k, hk⟩ := (hnum_lim.eventually (Iio_mem_nhds (sub_neg.mpr hlt))).exists
      set j := φ k
      dsimp only [ns, Function.comp_apply] at hk
      have hn2 : 2 ≤ n j := le_trans (by omega : 2 ≤ max j 3) (hn j)
      have hwa : M.a < w j := lt_trans (by linarith [hrH_δ j]) (hw_oo j).1
      have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) (hw_oo j).2.le
      have hneg_num : ((1 - M.F (w j)) / 2) * duopolyJn M (rL j) (n j) (w j) < rH j * br_Ah M (w j) := by
        have h1 : (((1 - M.F (w j)) / 2) * duopolyJn M (rL j) (n j) (w j)) / br_Ah M (w j) < rH j := by
          rw [mul_div_assoc]; linarith
        exact (div_lt_iff₀ hApos).mp h1
      have hdev := ((prop_dRH_exact M hm hn2 (hrL0 j) (hLt j) (hH1 j) (hw_oo j).1 hwa (hw_oo j).2 (hw_phi j)).2.1 hneg_num).2
      exact hnoDev j hdev
    · have hτ_pos : 0 < τ := by
        by_contra hle; push Not at hle
        have hτ0 : τ = 0 := le_antisymm hle hτ_nn
        rw [hτ0, zero_mul] at heq; linarith [lt_of_le_of_lt M.ha0 haH_lim]
      obtain ⟨k, h0, h1, h2, h3, hdev⟩ := duopoly_tau_pool_fails M hm hns haH_lim hrH_lt1 hτ_pos hτ_le1 heq
        hrH_lim hw_lim hdom_sub hα_lim'
      exact hnoDev (φ k) hdev
    · obtain ⟨k, hk⟩ := (hnum_lim.eventually (Ioi_mem_nhds (sub_pos.mpr hgt))).exists
      set j := φ k
      dsimp only [ns, Function.comp_apply] at hk
      have hn2 : 2 ≤ n j := le_trans (by omega : 2 ≤ max j 3) (hn j)
      have hwa : M.a < w j := lt_trans (by linarith [hrH_δ j]) (hw_oo j).1
      have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) (hw_oo j).2.le
      have hpos_num : rH j * br_Ah M (w j) < ((1 - M.F (w j)) / 2) * duopolyJn M (rL j) (n j) (w j) := by
        have h1 : rH j < (((1 - M.F (w j)) / 2) * duopolyJn M (rL j) (n j) (w j)) / br_Ah M (w j) := by
          rw [mul_div_assoc]; linarith
        exact (lt_div_iff₀ hApos).mp h1
      have hdev := ((prop_dRH_exact M hm hn2 (hrL0 j) (hLt j) (hH1 j) (hw_oo j).1 hwa (hw_oo j).2 (hw_phi j)).2.2 hpos_num).2
      exact hnoDev j hdev

/-! #### Block 5C: Unconditional Large-`n` Duopoly SPA Impossibility when `ψ₂(a) < 0` (and `a = 0`) -/

/-- Lower-segment revenue comparison for `thm_duopoly_uncond_part1`: for `0 ≤ rL ≤ rH < r₁` with
`M.a < r₁ < 1` and interior cutoff `w₁ ∈ (r₁, 1)` of `(rL, r₁)`, there exists a baseline SR cutoff
`w₀ ∈ [max rH M.a, w₁]` for `(rL, rH)` whose seller-`H` revenue satisfies
`R_H(r₁, w₁) - R_H(rH, w₀) ≥ -2 * n * A(w₁)^(n - 1)`. -/
private lemma duopoly_part1_lower_seg (M : Market) (hm : M.m = 2) {n : ℕ} (hn : 2 ≤ n)
    {rL rH r₁ w₁ : ℝ} (hrL0 : 0 ≤ rL) (hrLH : rL ≤ rH) (hrH_r1 : rH < r₁)
    (ha_r1 : M.a < r₁) (hr1_1 : r₁ < 1) (hw1 : w₁ ∈ Ioo r₁ 1)
    (hphi1 : br_cutoffPhi M rL r₁ n w₁ = 0) :
    let Mn := M.br_atN n
    ∃ w₀ ∈ Icc (max rH M.a) w₁,
      IsSR Mn (duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) (by linarith))
        (asymBaseVisit Mn w₀) ∧
      sellerRev Mn (SPA rH (by linarith) (by linarith)) (asymBaseVisit Mn w₀) (rivalIdx Mn) =
        duopolyRH_expr M n rH w₀ ∧
      -2 * (n : ℝ) * br_Ah M w₁ ^ (n - 1) ≤ duopolyRH_expr M n r₁ w₁ - duopolyRH_expr M n rH w₀ := by
  intro Mn
  have hrH0 : 0 ≤ rH := le_trans hrL0 hrLH
  have hrH1 : rH < 1 := lt_trans hrH_r1 hr1_1
  have hr1_0 : 0 ≤ r₁ := le_trans M.ha0 ha_r1.le
  have hwa1 : M.a < w₁ := lt_trans ha_r1 hw1.1
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  -- First show the algebraic lower bound works for ANY `w₀ ∈ Icc (max rH M.a) w₁`
  have hbound : ∀ w₀ ∈ Icc (max rH M.a) w₁,
      -2 * (n : ℝ) * br_Ah M w₁ ^ (n - 1) ≤ duopolyRH_expr M n r₁ w₁ - duopolyRH_expr M n rH w₀ := by
    intro w₀ hw₀
    have hw0_a : M.a ≤ w₀ := le_trans (le_max_right _ _) hw₀.1
    have hw0_1 : w₀ ≤ 1 := le_trans hw₀.2 hw1.2.le
    have hA_cont : ContinuousOn (br_Ah M) (Icc M.a 1) := (br_Ah_continuousOn M).mono (Icc_subset_Icc M.ha0 le_rfl)
    have htail_cont : ContinuousOn (fun u => u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) (Icc M.a 1) :=
      (((continuousOn_id.mul (continuousOn_const.sub hA_cont)).mul (hA_cont.pow (n - 2))).mul (M.hf_cont.div_const 2))
    have hi1 : IntervalIntegrable (fun u => u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) volume w₀ w₁ :=
      (htail_cont.mono (by rw [uIcc_of_le hw₀.2]; exact Icc_subset_Icc hw0_a hw1.2.le)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) volume w₁ 1 :=
      (htail_cont.mono (by rw [uIcc_of_le hw1.2.le]; exact Icc_subset_Icc hwa1.le le_rfl)).intervalIntegrable
    have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hdiff : duopolyRH_expr M n r₁ w₁ - duopolyRH_expr M n rH w₀ =
        (n : ℝ) * r₁ * ((1 - M.F w₁) / 2) * br_Ah M w₁ ^ (n - 1) -
        (n : ℝ) * rH * ((1 - M.F w₀) / 2) * br_Ah M w₀ ^ (n - 1) -
        (n : ℝ) * ((n : ℝ) - 1) * ∫ u in w₀..w₁, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) := by
      unfold duopolyRH_expr; rw [← hsp]; ring
    have hA0_pos := br_Ah_pos M (le_trans M.ha0 hw0_a) hw0_1
    have hA1_pos := br_Ah_pos M (le_trans M.ha0 hwa1.le) hw1.2.le
    have hA0_le_A1 : br_Ah M w₀ ≤ br_Ah M w₁ := by
      unfold br_Ah; linarith [M.F_strictMonoOn.monotoneOn ⟨hw0_a, hw0_1⟩ ⟨hwa1.le, hw1.2.le⟩ hw₀.2]
    have hT1_nn : 0 ≤ (n : ℝ) * r₁ * ((1 - M.F w₁) / 2) * br_Ah M w₁ ^ (n - 1) := by
      have hFw1 := (M.F_mem_Icc ⟨hwa1.le, hw1.2.le⟩).2
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hr1_0) (by linarith)) (pow_nonneg hA1_pos.le _)
    have hT2_le : (n : ℝ) * rH * ((1 - M.F w₀) / 2) * br_Ah M w₀ ^ (n - 1) ≤ (n : ℝ) * br_Ah M w₁ ^ (n - 1) := by
      have hFw0 := M.F_mem_Icc ⟨hw0_a, hw0_1⟩
      have hq_le1 : (1 - M.F w₀) / 2 ≤ 1 := by linarith [hFw0.1]
      have hq_nn : 0 ≤ (1 - M.F w₀) / 2 := by linarith [hFw0.2]
      have hpow_le : br_Ah M w₀ ^ (n - 1) ≤ br_Ah M w₁ ^ (n - 1) := pow_le_pow_left₀ hA0_pos.le hA0_le_A1 _
      have hrq : rH * ((1 - M.F w₀) / 2) ≤ 1 := by nlinarith only [hrH0, hrH1, hq_le1, hq_nn]
      have h1 : rH * ((1 - M.F w₀) / 2) * br_Ah M w₀ ^ (n - 1) ≤ 1 * br_Ah M w₁ ^ (n - 1) :=
        mul_le_mul hrq hpow_le (pow_nonneg hA0_pos.le _) zero_le_one
      rw [one_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ))
      linarith only [h2, show (n : ℝ) * rH * ((1 - M.F w₀) / 2) * br_Ah M w₀ ^ (n - 1) =
        (n : ℝ) * (rH * ((1 - M.F w₀) / 2) * br_Ah M w₀ ^ (n - 1)) by ring]
    -- Bound the tail integral by FTC on `u ↦ br_Ah M u ^ (n - 1)`
    have hFTC : ((n : ℝ) - 1) * ∫ u in w₀..w₁, br_Ah M u ^ (n - 2) * (M.f u / 2) =
        br_Ah M w₁ ^ (n - 1) - br_Ah M w₀ ^ (n - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw₀.2
        ((hA_cont.pow (n - 1)).mono (Icc_subset_Icc hw0_a hw1.2.le)) (fun u hu => ?_)
        (((continuousOn_const.mul ((hA_cont.pow (n - 2)).mul (M.hf_cont.div_const 2))).mono
          (by rw [uIcc_of_le hw₀.2]; exact Icc_subset_Icc hw0_a hw1.2.le)).intervalIntegrable)
      have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn2c : n - 1 - 1 = n - 2 := by omega
      have hd := (br_Ah_hasDerivAt M ⟨lt_of_le_of_lt hw0_a hu.1, lt_trans hu.2 hw1.2⟩).fun_pow (n - 1)
      rw [hn1c, hn2c] at hd
      exact hd.congr_deriv (by ring)
    have htail_le : ∫ u in w₀..w₁, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) ≤
        ∫ u in w₀..w₁, br_Ah M u ^ (n - 2) * (M.f u / 2) := by
      refine intervalIntegral.integral_mono_on hw₀.2 hi1
        ((((hA_cont.pow (n - 2)).mul (M.hf_cont.div_const 2)).mono
          (by rw [uIcc_of_le hw₀.2]; exact Icc_subset_Icc hw0_a hw1.2.le)).intervalIntegrable) fun u hu => ?_
      have hu_cc : u ∈ Icc M.a 1 := ⟨le_trans hw0_a hu.1, le_trans hu.2 hw1.2.le⟩
      have hAu := br_Ah_bounds M (le_trans M.ha0 hu_cc.1) hu_cc.2
      have hfu := M.hf_pos u hu_cc
      have hu0 : 0 ≤ u := le_trans M.ha0 hu_cc.1
      have hu1A : u * (1 - br_Ah M u) ≤ 1 := by nlinarith only [hu0, hu_cc.2, hAu.1, hAu.2]
      have hfac_nn : 0 ≤ br_Ah M u ^ (n - 2) * (M.f u / 2) := mul_nonneg (pow_nonneg (by linarith [hAu.1]) _) (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hu1A hfac_nn
      linarith only [h1, show u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) =
        u * (1 - br_Ah M u) * (br_Ah M u ^ (n - 2) * (M.f u / 2)) by ring]
    have hT3_le : (n : ℝ) * ((n : ℝ) - 1) * ∫ u in w₀..w₁, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) ≤
        (n : ℝ) * br_Ah M w₁ ^ (n - 1) := by
      have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      have h1 : ((n : ℝ) - 1) * ∫ u in w₀..w₁, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) ≤
          br_Ah M w₁ ^ (n - 1) := by
        have := mul_le_mul_of_nonneg_left htail_le hn1_nn
        rw [hFTC] at this; linarith [pow_nonneg hA0_pos.le (n - 1)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n : ℝ))
      linarith only [h2, show (n : ℝ) * ((n : ℝ) - 1) * ∫ u in w₀..w₁, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2) =
        (n : ℝ) * (((n : ℝ) - 1) * ∫ u in w₀..w₁, u * (1 - br_Ah M u) * br_Ah M u ^ (n - 2) * (M.f u / 2)) by ring]
    rw [hdiff]; linarith only [hT1_nn, hT2_le, hT3_le]
  -- Now construct `w₀ ∈ Icc (max rH M.a) w₁`
  by_cases heq : rL = rH
  · refine ⟨max rH M.a, ⟨le_rfl, max_le (lt_trans hrH_r1 hw1.1).le hwa1.le⟩, ?_, ?_, hbound _ ⟨le_rfl, max_le (lt_trans hrH_r1 hw1.1).le hwa1.le⟩⟩
    · have hprof : duopolySPAProfile Mn rL rH hrL0 (by linarith) (by linarith) (by linarith) =
          duopolySPAProfile Mn rH rH hrH0 hrH1.le hrH0 hrH1.le := by
        funext j; unfold duopolySPAProfile; split_ifs <;> simp [heq]
      rw [hprof]; exact duopoly_base_isSR_eq M hm hn hrH0 hrH1
    · rw [← br_spa_eq hrH0 hrH1.le]
      exact duopolyRH_exact M hm hn hrH0 hrH1 (le_max_left _ _) (le_max_right _ _) (max_le hrH1.le M.ha1.le)
  · have hrLt : rL < rH := lt_of_le_of_ne hrLH heq
    set u₀ := max rH M.a
    have hu0_lt_w1 : u₀ < w₁ := max_lt (lt_trans hrH_r1 hw1.1) hwa1
    have hphi_u0 : 0 < br_cutoffPhi M rL rH n u₀ := by
      by_cases hHa : rH ≤ M.a
      · have hu0_eq : u₀ = M.a := max_eq_right hHa
        rw [hu0_eq]; unfold br_cutoffPhi br_Ah
        rw [M.hF_a]
        have hcon : ∫ v in rL..M.a, ((1 - 0) / 2 + M.F v) ^ (n - 1) = (M.a - rL) * (1 / 2) ^ (n - 1) := by
          rw [intervalIntegral_congr_Ioo (le_trans hrLt.le hHa) (g := fun _ => (1 / 2 : ℝ) ^ (n - 1))
            (fun v hv => by rw [M.hF_below v hv.2.le]; ring), intervalIntegral.integral_const, smul_eq_mul]
        rw [hcon]
        have heq_sub : (M.a - rL) * (1 / 2) ^ (n - 1) - (M.a - rH) * ((1 + 0) / 2) ^ (n - 1) =
            (rH - rL) * (1 / 2) ^ (n - 1) := by ring
        rw [heq_sub]; exact mul_pos (sub_pos.mpr hrLt) (by positivity)
      · push Not at hHa
        have hu0_eq : u₀ = rH := max_eq_left hHa.le
        rw [hu0_eq]; unfold br_cutoffPhi; simp only [sub_self, zero_mul, sub_zero]
        have hFH_lt1 : M.F rH < 1 := by
          rw [← M.hF_1]; exact M.F_strictMonoOn ⟨hHa.le, hrH1.le⟩ (right_mem_Icc.mpr M.ha1.le) hrH1
        apply intervalIntegral.integral_pos hrLt
          ((continuousOn_const.add (hFc.mono (Icc_subset_Icc hrL0 hrH1.le))).pow (n - 1))
          (fun v hv => by
            dsimp only [Pi.pow_apply, Pi.add_apply]
            exact pow_nonneg (by linarith [hFH_lt1, (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1.le, le_trans hv.2 hrH1.le⟩).1]) _)
        refine ⟨(rL + rH) / 2, ⟨by linarith, by linarith⟩, by
          dsimp only [Pi.pow_apply, Pi.add_apply]
          exact pow_pos (by linarith [hFH_lt1, (br_F_mem_Icc_zero_one M (v := (rL + rH) / 2) ⟨by linarith, by linarith⟩).1]) _⟩
    have hphi_w1 : br_cutoffPhi M rL rH n w₁ < 0 := by
      have hA1_pos := br_Ah_pos M (le_trans M.ha0 hwa1.le) hw1.2.le
      have hrel : br_cutoffPhi M rL rH n w₁ = br_cutoffPhi M rL r₁ n w₁ - (r₁ - rH) * br_Ah M w₁ ^ (n - 1) := by
        unfold br_cutoffPhi; ring
      rw [hrel, hphi1, zero_sub]
      linarith [mul_pos (sub_pos.mpr hrH_r1) (pow_pos hA1_pos (n - 1))]
    have hcont := (br_cutoffPhi_continuousOn M n hn hrL0 hrLt hrH1).mono
      (Icc_subset_Icc (le_max_left rH M.a) hw1.2.le)
    obtain ⟨w₀, hw₀_cc, hw₀_phi⟩ := intermediate_value_Icc' hu0_lt_w1.le hcont ⟨hphi_w1.le, hphi_u0.le⟩
    have hw₀_oo : w₀ ∈ Ioo u₀ w₁ := by
      refine ⟨lt_of_le_of_ne hw₀_cc.1 ?_, lt_of_le_of_ne hw₀_cc.2 ?_⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    refine ⟨w₀, hw₀_cc, ?_, ?_, hbound w₀ hw₀_cc⟩
    · exact duopoly_base_isSR_interior M hm hn hrL0 hrLt hrH1
        (lt_of_le_of_lt (le_max_left _ _) hw₀_oo.1) (lt_of_le_of_lt (le_max_right _ _) hw₀_oo.1)
        (lt_trans hw₀_oo.2 hw1.2) hw₀_phi
    · rw [← br_spa_eq hrH0 hrH1.le]
      exact duopolyRH_exact M hm hn hrH0 hrH1 (le_trans (le_max_left _ _) hw₀_cc.1)
        (le_trans (le_max_right _ _) hw₀_cc.1) (le_trans hw₀_cc.2 hw1.2.le)

/-- Upper-segment MVT lower bound for `thm_duopoly_uncond_part1`: if
`q_w * J_n(w) - r(w) * A(w) ≥ c * A(w)` for all `w ∈ [w₁, w₂]`, then
`R_H(r(w₂), w₂) - R_H(r(w₁), w₁) ≥ c * (A(w₂)^n - A(w₁)^n)`. -/
private lemma duopoly_part1_upper_seg (M : Market) {n : ℕ} (hn : 2 ≤ n) {rL w₁ w₂ c : ℝ}
    (hrL0 : 0 ≤ rL) (hrL_w1 : rL < w₁) (ha_w1 : M.a < w₁) (hw12 : w₁ ≤ w₂) (hw2_1 : w₂ < 1)
    (hderiv_lb : ∀ w ∈ Icc w₁ w₂,
      c * br_Ah M w ≤ ((1 - M.F w) / 2) * duopolyJn M rL n w - duopolyRofW M rL n w * br_Ah M w) :
    c * (br_Ah M w₂ ^ n - br_Ah M w₁ ^ n) ≤
      duopolyRH_expr M n (duopolyRofW M rL n w₂) w₂ - duopolyRH_expr M n (duopolyRofW M rL n w₁) w₁ := by
  let G : ℝ → ℝ := fun t => duopolyRH_expr M n (duopolyRofW M rL n t) t - c * br_Ah M t ^ n
  have hGd : ∀ w ∈ Icc w₁ w₂,
      HasDerivAt G ((n : ℝ) * (M.f w / 2) * br_Ah M w ^ (n - 2) *
        (((1 - M.F w) / 2) * duopolyJn M rL n w - duopolyRofW M rL n w * br_Ah M w - c * br_Ah M w)) w := by
    intro w hw
    have hw_oo : w ∈ Ioo M.a 1 := ⟨lt_of_lt_of_le ha_w1 hw.1, lt_of_le_of_lt hw.2 hw2_1⟩
    have h1 := duopolyRHofW_hasDerivAt M hn hrL0 (lt_of_lt_of_le hrL_w1 hw.1) hw_oo
    have h2 := ((br_Ah_hasDerivAt M hw_oo).fun_pow n).const_mul c
    refine (h1.fun_sub h2).congr_deriv ?_
    have hApow : br_Ah M w ^ (n - 2) * br_Ah M w = br_Ah M w ^ (n - 1) := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [← hApow]; ring
  have hmono : MonotoneOn G (Icc w₁ w₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc w₁ w₂)
    · exact fun w hw => (hGd w hw).continuousAt.continuousWithinAt
    · exact fun w hw => (hGd w (interior_subset hw)).differentiableAt.differentiableWithinAt
    · intro w hw
      have hw_cc : w ∈ Icc w₁ w₂ := interior_subset hw
      rw [(hGd w hw_cc).deriv]
      have hfw := M.hf_pos w ⟨(lt_of_lt_of_le ha_w1 hw_cc.1).le, (lt_of_le_of_lt hw_cc.2 hw2_1).le⟩
      have hAw := br_Ah_pos M (le_trans M.ha0 (lt_of_lt_of_le ha_w1 hw_cc.1).le) (lt_of_le_of_lt hw_cc.2 hw2_1).le
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (pow_nonneg hAw.le _))
        (sub_nonneg.mpr (hderiv_lb w hw_cc))
  have hle := hmono (left_mem_Icc.mpr hw12) (right_mem_Icc.mpr hw12) hw12
  dsimp only [G] at hle; linarith

/-- Uniform interior cutoff existence `w ∈ (r, r + ε₀/4)` for `r ∈ [M.a + ε₀, M.a + 2 ε₀]`
and any low reserve `0 ≤ rL < M.a + ε₀ / 2` once `M.a * ρ₁^(n-1) + 1 / (n * fmin) < ε₀ / 4`. -/
private lemma duopoly_part1_cutoff (M : Market) {n : ℕ} (hn2 : 2 ≤ n)
    {ε₀ fmin fmax rL r : ℝ} (hε₀ : 0 < ε₀) (h3ε₀ : M.a + 3 * ε₀ < 1)
    (hfmin : 0 < fmin) (hf_lo : ∀ v ∈ Icc M.a 1, fmin ≤ M.f v) (hf_hi : ∀ v ∈ Icc M.a 1, M.f v ≤ fmax)
    (hrL0 : 0 ≤ rL) (hrL_small : rL < M.a + ε₀ / 2)
    (hr1 : M.a + ε₀ ≤ r) (hr2 : r ≤ M.a + 2 * ε₀)
    (hgap : M.a * ((1 - M.F (M.a + ε₀)) / (1 + M.F (M.a + ε₀))) ^ (n - 1) + 1 / ((n : ℝ) * fmin) < ε₀ / 4) :
    ∃ w ∈ Ioo r (r + ε₀ / 4), w < 1 ∧ br_cutoffPhi M rL r n w = 0 := by
  set r₁ := M.a + ε₀
  have hr1_gt_a : M.a < r₁ := by dsimp [r₁]; linarith
  have hr1_lt_1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hFr1_nn : 0 ≤ M.F r₁ := (M.F_mem_Icc ⟨hr1_gt_a.le, hr1_lt_1.le⟩).1
  have hFr1_le1 : M.F r₁ ≤ 1 := (M.F_mem_Icc ⟨hr1_gt_a.le, hr1_lt_1.le⟩).2
  set ρ₁ := (1 - M.F r₁) / (1 + M.F r₁)
  have hρ1_nn : 0 ≤ ρ₁ := div_nonneg (by linarith) (by linarith)
  have hr_lt1 : r < 1 := by linarith
  have hr_gt_a : M.a < r := by linarith
  have hrLr : rL < r := by linarith
  have hphi1_neg : br_cutoffPhi M rL r n 1 < 0 := by
    unfold br_cutoffPhi br_Ah; rw [M.hF_1]
    have h11 : ((1 + 1) / 2 : ℝ) ^ (n - 1) = 1 := by norm_num
    rw [h11, mul_one]
    have hsp := duopoly_pow_ratio_bounds M hn2 hrL0 (le_max_left rL M.a) (le_max_right rL M.a)
      (max_le (lt_trans hrLr hr_lt1).le M.ha1.le) le_rfl hfmin (fun v hv => hf_lo v ⟨le_trans (le_max_right _ _) hv.1, hv.2⟩)
      (fun v hv => hf_hi v ⟨le_trans (le_max_right _ _) hv.1, hv.2⟩)
    have hA1 : br_Ah M 1 = 1 := by unfold br_Ah; rw [M.hF_1]; ring
    have h0_lo : ∫ v in rL..max rL M.a, ((0 + M.F v) / 1) ^ (n - 1) = 0 := by
      by_cases hLa : M.a ≤ rL
      · rw [max_eq_left hLa, intervalIntegral.integral_same]
      · push Not at hLa; rw [max_eq_right hLa.le]
        rw [intervalIntegral_congr_Ioo hLa.le (g := fun _ => 0) (fun v hv => by
          rw [M.hF_below v hv.2.le]; simp [zero_pow (by omega : n - 1 ≠ 0)]), intervalIntegral.integral_zero]
    have h1_hi : ∫ v in max rL M.a..1, ((0 + M.F v) / 1) ^ (n - 1) ≤ 1 / ((n : ℝ) * fmin) := by
      have h2 := hsp.2.1; rw [M.hF_1, hA1] at h2
      simp only [sub_self, zero_div] at h2
      have hnn : 0 ≤ ((0 + M.F (max rL M.a)) / 1) ^ n := pow_nonneg (by
        linarith [(br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 (le_max_right _ _), max_le (lt_trans hrLr hr_lt1).le M.ha1.le⟩).1]) n
      have h3 : (n : ℝ) * ∫ v in max rL M.a..1, ((0 + M.F v) / 1) ^ (n - 1) ≤ 1 / fmin := by
        have : 1 - ((0 + M.F (max rL M.a)) / 1) ^ n ≤ 1 := by linarith
        exact le_trans h2 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left this (by positivity))
      have hnR : (0 : ℝ) < (n : ℝ) := by positivity
      rw [le_div_iff₀ (mul_pos hnR hfmin)]
      have h4 := (le_div_iff₀ hfmin).mp h3
      linarith only [h4, show (∫ v in max rL M.a..1, ((0 + M.F v) / 1) ^ (n - 1)) * ((n : ℝ) * fmin) =
        (n : ℝ) * (∫ v in max rL M.a..1, ((0 + M.F v) / 1) ^ (n - 1)) * fmin by ring]
    have heq_int : ∫ v in rL..1, ((1 - 1) / 2 + M.F v) ^ (n - 1) =
        ∫ v in rL..1, ((0 + M.F v) / 1) ^ (n - 1) :=
      intervalIntegral.integral_congr fun v _ => by ring
    rw [heq_int]
    have hsplit := hsp.2.2; rw [M.hF_1, hA1] at hsplit; simp only [sub_self, zero_div] at hsplit
    rw [hsplit, h0_lo, zero_add]
    have h1mr : ε₀ < 1 - r := by linarith
    have hnn_a : 0 ≤ M.a * ρ₁ ^ (n - 1) := mul_nonneg M.ha0 (pow_nonneg hρ1_nn _)
    linarith only [h1_hi, hgap, hnn_a, h1mr, hε₀]
  have hFc : ContinuousOn M.F (Icc 0 1) := br_F_continuousOn_zero_one M
  have hFr_lt1 : M.F r < 1 := by rw [← M.hF_1]; exact M.F_strictMonoOn ⟨hr_gt_a.le, hr_lt1.le⟩ (right_mem_Icc.mpr M.ha1.le) hr_lt1
  have hphi_r : 0 < br_cutoffPhi M rL r n r := by
    unfold br_cutoffPhi; simp only [sub_self, zero_mul, sub_zero]
    apply intervalIntegral.integral_pos hrLr
      ((continuousOn_const.add (hFc.mono (Icc_subset_Icc hrL0 hr_lt1.le))).pow (n - 1))
      (fun v hv => by
        dsimp only [Pi.pow_apply, Pi.add_apply]
        exact pow_nonneg (by linarith [hFr_lt1, (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1.le, le_trans hv.2 hr_lt1.le⟩).1]) _)
    refine ⟨(rL + r) / 2, ⟨by linarith, by linarith⟩, by
      dsimp only [Pi.pow_apply, Pi.add_apply]
      exact pow_pos (by linarith [hFr_lt1, (br_F_mem_Icc_zero_one M (v := (rL + r) / 2) ⟨by linarith, by linarith⟩).1]) _⟩
  obtain ⟨w, hw_cc, hw_phi⟩ := intermediate_value_Icc' hr_lt1.le (br_cutoffPhi_continuousOn M n hn2 hrL0 hrLr hr_lt1)
    ⟨hphi1_neg.le, hphi_r.le⟩
  have hw_oo : w ∈ Ioo r 1 := by
    refine ⟨lt_of_le_of_ne hw_cc.1 ?_, lt_of_le_of_ne hw_cc.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hwa : M.a < w := lt_trans hr_gt_a hw_oo.1
  have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) hw_oo.2.le
  have hA_le1 := (br_Ah_bounds M (le_trans M.ha0 hwa.le) hw_oo.2.le).2
  have hbal : w - r = ∫ v in rL..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) := by
    unfold br_cutoffPhi at hw_phi; simp_rw [div_pow]; rw [intervalIntegral.integral_div]
    exact (eq_div_iff (pow_pos hApos _).ne').mpr (by linarith)
  set v_lo := max rL M.a
  have hbd := duopoly_pow_ratio_bounds M hn2 hrL0 (le_max_left _ _) (le_max_right _ _)
    (max_le (lt_trans hrLr hw_oo.1).le hwa.le) hw_oo.2.le hfmin
    (fun v hv => hf_lo v ⟨le_trans (le_max_right _ _) hv.1, le_trans hv.2 hw_oo.2.le⟩)
    (fun v hv => hf_hi v ⟨le_trans (le_max_right _ _) hv.1, le_trans hv.2 hw_oo.2.le⟩)
  have hi_hi : ∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤ 1 / ((n : ℝ) * fmin) := by
    have hrat_nn : 0 ≤ ((1 - M.F w) / 2 + M.F v_lo) / br_Ah M w := div_nonneg (by
      linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2,
        (br_F_mem_Icc_zero_one M ⟨le_trans M.ha0 (le_max_right _ _), le_trans (max_le (lt_trans hrLr hw_oo.1).le hwa.le) hw_oo.2.le⟩).1]) hApos.le
    have h1 : (n : ℝ) * ∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤ 1 / fmin :=
      le_trans (le_trans hbd.2.1 (by
        have : 1 - (((1 - M.F w) / 2 + M.F v_lo) / br_Ah M w) ^ n ≤ 1 := by linarith [pow_nonneg hrat_nn n]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left this (div_nonneg hApos.le hfmin.le)))
        (div_le_div_of_nonneg_right hA_le1 hfmin.le)
    have hnR : (0 : ℝ) < (n : ℝ) := by positivity
    rw [le_div_iff₀ (mul_pos hnR hfmin)]
    have h5 := (le_div_iff₀ hfmin).mp h1
    linarith only [h5, show (∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1)) * ((n : ℝ) * fmin) =
      (n : ℝ) * (∫ v in v_lo..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1)) * fmin by ring]
  have hi_lo : ∫ v in rL..v_lo, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) ≤ M.a * ρ₁ ^ (n - 1) := by
    by_cases hLa : M.a ≤ rL
    · rw [show v_lo = rL from max_eq_left hLa, intervalIntegral.integral_same]
      exact mul_nonneg M.ha0 (pow_nonneg hρ1_nn _)
    · push Not at hLa; rw [show v_lo = M.a from max_eq_right hLa.le]
      have h1Fw : (0 : ℝ) < 1 + M.F w := by linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).1]
      have hcon : ∫ v in rL..M.a, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 1) =
          (M.a - rL) * ((1 - M.F w) / (1 + M.F w)) ^ (n - 1) := by
        rw [intervalIntegral_congr_Ioo hLa.le (g := fun _ => ((1 - M.F w) / (1 + M.F w)) ^ (n - 1)) (fun v hv => by
          rw [M.hF_below v hv.2.le]; congr 1; unfold br_Ah; field_simp [h1Fw.ne']; ring),
          intervalIntegral.integral_const, smul_eq_mul]
      rw [hcon]
      have hFw_ge : M.F r₁ ≤ M.F w := M.F_strictMonoOn.monotoneOn ⟨hr1_gt_a.le, hr1_lt_1.le⟩ ⟨hwa.le, hw_oo.2.le⟩ (le_trans hr1 hw_oo.1.le)
      have hFw_le1 := (M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2
      have hrat_le : (1 - M.F w) / (1 + M.F w) ≤ ρ₁ := by
        dsimp [ρ₁]; rw [div_le_div_iff₀ h1Fw (by linarith)]; nlinarith
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (div_nonneg (by linarith) h1Fw.le) hrat_le _)
        (pow_nonneg (div_nonneg (by linarith) h1Fw.le) _) M.ha0
  exact ⟨w, ⟨hw_oo.1, by linarith only [hbal, hbd.2.2, hi_lo, hi_hi, hgap]⟩, hw_oo.2, hw_phi⟩

/-- **Unconditional Large-`n` Duopoly SPA Impossibility, Part 1 (`thm_duopoly_uncond_part1`)**:
Under Assumption 1 alone (`M.m = 2`), whenever `M.psi M.a < 0` (in particular whenever `M.a = 0`),
there exists `N₀` such that for EVERY `n ≥ N₀` and EVERY `0 ≤ rL ≤ rH ≤ 1`, the pure-SPA duopoly
profile `(SPA(rL), SPA(rH))` admits a strictly profitable unilateral deviation in `HierarchicalMech`! -/
theorem thm_duopoly_uncond_part1 (M : Market) (hm : M.m = 2) (hpsi : M.psi M.a < 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (rL rH : ℝ) (hrL0 : 0 ≤ rL) (hrLH : rL ≤ rH) (hrH1 : rH ≤ 1),
      HasProfitableDeviation (M.br_atN n)
        (duopolySPAProfile (M.br_atN n) rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1) := by
  obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
  obtain ⟨v_max, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr M.ha1.le) M.hf_cont
  -- 1. Pick `ε₀ > 0` and `c > 0` so `((1 - F v)/2) / f v - v ≥ 2 c` on `[a, a + 3 ε₀]`
  set c := (-M.psi M.a) / 4
  have hc : 0 < c := by dsimp [c]; linarith
  have hpsi_cont : ContinuousOn (fun v => ((1 - M.F v) / 2) / M.f v - v) (Icc M.a 1) :=
    (((continuousOn_const.sub M.F_continuousOn).div_const 2).div M.hf_cont (fun v hv => (M.hf_pos v hv).ne')).sub continuousOn_id
  have hpsi_a_eq : ((1 - M.F M.a) / 2) / M.f M.a - M.a = -M.psi M.a := by
    unfold Market.psi; rw [hm]; push_cast; field_simp [(M.hf_pos M.a (left_mem_Icc.mpr M.ha1.le)).ne']; ring
  obtain ⟨ε₁, hε₁, hpsi_near⟩ :=
    Metric.continuousWithinAt_iff.mp (hpsi_cont M.a (left_mem_Icc.mpr M.ha1.le)) (2 * c) (by positivity)
  set ε₀ := min ((1 - M.a) / 4) (ε₁ / 4)
  have hε₀ : 0 < ε₀ := lt_min (by linarith [M.ha1]) (by positivity)
  have h3ε₀ : M.a + 3 * ε₀ < 1 := by linarith [min_le_left ((1 - M.a) / 4) (ε₁ / 4)]
  have hpsi_box : ∀ v ∈ Icc M.a (M.a + 3 * ε₀), 2 * c ≤ ((1 - M.F v) / 2) / M.f v - v := by
    intro v hv
    have hv_cc : v ∈ Icc M.a 1 := ⟨hv.1, by linarith [hv.2, h3ε₀]⟩
    have hd : dist v M.a < ε₁ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
      linarith [hv.2, min_le_right ((1 - M.a) / 4) (ε₁ / 4)]
    have h := hpsi_near hv_cc hd
    rw [Real.dist_eq, hpsi_a_eq, abs_lt] at h; dsimp [c] at h ⊢; linarith
  -- 2. Uniform continuity of `M.f` on `[M.a, 1]` → choose `η > 0` with `f v ≤ f w + δ_f`
  set δ_f := c * fmin ^ 2
  have hδf : 0 < δ_f := by positivity
  obtain ⟨η₁, hη₁, hf_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous M.hf_cont) δ_f hδf
  set η := min (ε₀ / 4) (η₁ / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le_ε : η ≤ ε₀ / 4 := min_le_left _ _
  have hf_shift : ∀ w ∈ Icc (M.a + ε₀) (M.a + 3 * ε₀), ∀ v ∈ Icc (w - η) w, M.f v ≤ M.f w + δ_f := by
    intro w hw v hv
    have hw_cc : w ∈ Icc M.a 1 := ⟨by linarith [hw.1], by linarith [hw.2, h3ε₀]⟩
    have hv_cc : v ∈ Icc M.a 1 := ⟨by linarith [hw.1, hv.1, hη_le_ε], by linarith [hv.2, hw.2, h3ε₀]⟩
    have hd : dist v w < η₁ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hv.2)]
      linarith [hv.1, min_le_right (ε₀ / 4) (η₁ / 2)]
    have h := hf_uc v hv_cc w hw_cc hd
    rw [Real.dist_eq, abs_lt] at h; linarith
  -- 3. Compact theorem rules out `rH ≥ M.a + ε₀ / 2` for `n ≥ N₁`
  obtain ⟨N₁, hN₁⟩ := thm_duopoly_compact M hm (δ := ε₀ / 2) (by positivity)
  -- 4. Choose large `N₂` for uniform cutoff gap, tail decay, and exponential domination
  set r₁ := M.a + ε₀
  set r₂ := M.a + 2 * ε₀
  set w_mid := M.a + 5 * ε₀ / 4
  have hr1_gt_a : M.a < r₁ := by dsimp [r₁]; linarith
  have hr1_lt_1 : r₁ < 1 := by dsimp [r₁]; linarith
  have hr2_gt_a : M.a < r₂ := by dsimp [r₂]; linarith
  have hr2_lt_1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hFr1_pos : 0 < M.F r₁ := by
    rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) ⟨hr1_gt_a.le, hr1_lt_1.le⟩ hr1_gt_a
  have hFr1_le1 : M.F r₁ ≤ 1 := (M.F_mem_Icc ⟨hr1_gt_a.le, hr1_lt_1.le⟩).2
  set ρ₁ := (1 - M.F r₁) / (1 + M.F r₁)
  have hρ1_nn : 0 ≤ ρ₁ := div_nonneg (by linarith) (by linarith)
  have hρ1_lt1 : ρ₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hgap_lim : Tendsto (fun n : ℕ => M.a * ρ₁ ^ (n - 1) + 1 / ((n : ℝ) * fmin)) atTop (nhds 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ1_nn hρ1_lt1).comp (tendsto_sub_atTop_nat 1)).const_mul M.a
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hfmin)
    simpa using h1.add h2
  have hfη_le1 : fmin * η ≤ 1 := by
    have h1 : M.F (M.a + η) - M.F M.a = ∫ v in M.a..(M.a + η), M.f v :=
      M.F_sub_eq_integral le_rfl (by linarith) (by linarith)
    have h2 : fmin * η ≤ ∫ v in M.a..(M.a + η), M.f v := by
      have hc' : ∫ _ in M.a..(M.a + η), fmin = fmin * η := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hc']
      exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        ((M.hf_cont.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable)
        (fun v hv => hf_lo v ⟨hv.1, by linarith [hv.2]⟩)
    have h3 := (M.F_mem_Icc (v := M.a + η) ⟨by linarith, by linarith⟩).2
    rw [M.hF_a, sub_zero] at h1; linarith
  have htail_lim : Tendsto (fun n : ℕ => (1 - fmin * η) ^ (n - 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by nlinarith)).comp (tendsto_sub_atTop_nat 1)
  have hw_mid_cc : w_mid ∈ Icc M.a 1 := ⟨by dsimp [w_mid]; linarith, by dsimp [w_mid]; linarith⟩
  have hAw_mid_pos : 0 < br_Ah M w_mid := br_Ah_pos M (le_trans M.ha0 hw_mid_cc.1) hw_mid_cc.2
  have hAr2_pos : 0 < br_Ah M r₂ := br_Ah_pos M (le_trans M.ha0 hr2_gt_a.le) hr2_lt_1.le
  have hAw_lt_Ar2 : br_Ah M w_mid < br_Ah M r₂ := by
    unfold br_Ah
    have hlt := M.F_strictMonoOn hw_mid_cc ⟨hr2_gt_a.le, hr2_lt_1.le⟩ (by dsimp [w_mid, r₂]; linarith)
    linarith
  set ρ₂ := br_Ah M w_mid / br_Ah M r₂
  have hρ2_pos : 0 < ρ₂ := div_pos hAw_mid_pos hAr2_pos
  have hρ2_lt1 : ρ₂ < 1 := (div_lt_one hAr2_pos).mpr hAw_lt_Ar2
  have hdom_lim : Tendsto (fun n : ℕ => c * (1 - ρ₂ ^ n) - (2 / br_Ah M w_mid) * ((n : ℝ) * ρ₂ ^ n))
      atTop (nhds c) := by
    have h1 : Tendsto (fun n : ℕ => c * (1 - ρ₂ ^ n)) atTop (nhds c) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hρ2_pos.le hρ2_lt1)).const_mul c
      simpa using h
    have h2 : Tendsto (fun n : ℕ => (2 / br_Ah M w_mid) * ((n : ℝ) * ρ₂ ^ n)) atTop (nhds 0) := by
      have h := (tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := ρ₂) hρ2_pos.le hρ2_lt1).const_mul (2 / br_Ah M w_mid)
      simpa only [pow_one, mul_zero] using h
    simpa using h1.sub h2
  have hall_ev : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧
      M.a * ρ₁ ^ (n - 1) + 1 / ((n : ℝ) * fmin) < ε₀ / 4 ∧
      (1 - fmin * η) ^ (n - 1) ≤ c * fmin ∧
      0 < c * (1 - ρ₂ ^ n) - (2 / br_Ah M w_mid) * ((n : ℝ) * ρ₂ ^ n) := by
    filter_upwards [eventually_ge_atTop 3,
      hgap_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε₀ / 4)),
      htail_lim.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < c * fmin)),
      hdom_lim.eventually (Ioi_mem_nhds hc)] with n h3 hgap htail hdom
    exact ⟨h3, hgap, htail, hdom⟩
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hall_ev
  refine ⟨max N₁ N₂, fun n hn rL rH hrL0 hrLH hrH1 => ?_⟩
  by_cases hH_big : M.a + ε₀ / 2 ≤ rH
  · exact hN₁ n (le_trans (le_max_left _ _) hn) rL rH hrL0 hrLH hrH1 hH_big
  · push Not at hH_big
    obtain ⟨hn3, hgap, htail, hdom⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
    have hn2 : 2 ≤ n := by omega
    have hrL_small : rL < M.a + ε₀ / 2 := lt_of_le_of_lt hrLH hH_big
    set Mn := M.br_atN n
    -- Existence of interior cutoffs `w_r ∈ (r, r + ε₀/4)` for BOTH `r₁ = a + ε₀` and `r₂ = a + 2 ε₀`!
    obtain ⟨w₁, hw1_in, hw1_lt1, hphi1⟩ := duopoly_part1_cutoff M hn2 hε₀ h3ε₀ hfmin hf_lo
      (fun v hv => hf_max hv) hrL0 hrL_small le_rfl (by linarith) hgap
    obtain ⟨w₂, hw2_in, hw2_lt1, hphi2⟩ := duopoly_part1_cutoff M hn2 hε₀ h3ε₀ hfmin hf_lo
      (fun v hv => hf_max hv) hrL0 hrL_small (by linarith) le_rfl hgap
    have hw1_le_w2 : w₁ ≤ w₂ := by linarith [hw1_in.2, hw2_in.1]
    have hRw1 : duopolyRofW M rL n w₁ = r₁ := by
      unfold duopolyRofW; unfold br_cutoffPhi at hphi1
      have hA1 := br_Ah_pos M (le_trans M.ha0 (lt_trans hr1_gt_a hw1_in.1).le) hw1_lt1.le
      rw [show ∫ v in rL..w₁, ((1 - M.F w₁) / 2 + M.F v) ^ (n - 1) = (w₁ - r₁) * br_Ah M w₁ ^ (n - 1) by linarith,
        mul_div_cancel_right₀ _ (pow_pos hA1 _).ne']; ring
    have hRw2 : duopolyRofW M rL n w₂ = r₂ := by
      unfold duopolyRofW; unfold br_cutoffPhi at hphi2
      have hA2 := br_Ah_pos M (le_trans M.ha0 (lt_trans hr2_gt_a hw2_in.1).le) hw2_lt1.le
      rw [show ∫ v in rL..w₂, ((1 - M.F w₂) / 2 + M.F v) ^ (n - 1) = (w₂ - r₂) * br_Ah M w₂ ^ (n - 1) by linarith,
        mul_div_cancel_right₀ _ (pow_pos hA2 _).ne']; ring
    -- Apply lower-segment bound & upper-segment MVT bound!
    obtain ⟨w₀, hw0_cc, hSR_base, hrev_base, hlow_bd⟩ := duopoly_part1_lower_seg M hm hn2 hrL0 hrLH
      (by dsimp [r₁]; linarith) hr1_gt_a hr1_lt_1 ⟨hw1_in.1, hw1_lt1⟩ hphi1
    have hup_bd : c * (br_Ah M w₂ ^ n - br_Ah M w₁ ^ n) ≤
        duopolyRH_expr M n r₂ w₂ - duopolyRH_expr M n r₁ w₁ := by
      rw [← hRw1, ← hRw2]
      refine duopoly_part1_upper_seg M hn2 hrL0 (by linarith [hrL_small, hw1_in.1])
        (lt_trans hr1_gt_a hw1_in.1) hw1_le_w2 hw2_lt1 fun w hw => ?_
      have hw_box : w ∈ Icc (M.a + ε₀) (M.a + 3 * ε₀) :=
        ⟨le_trans hw1_in.1.le hw.1, by linarith [hw.2, hw2_in.2]⟩
      have hw_cc : w ∈ Icc M.a 1 := ⟨by linarith [hw_box.1], by linarith [hw_box.2, h3ε₀]⟩
      have hApos := br_Ah_pos M (le_trans M.ha0 hw_cc.1) hw_cc.2
      have hAle1 := (br_Ah_bounds M (le_trans M.ha0 hw_cc.1) hw_cc.2).2
      have hfw := M.hf_pos w hw_cc
      have hfw_ge : fmin ≤ M.f w := hf_lo w hw_cc
      have hwη_rL : rL ≤ w - η := by linarith [hrL_small, hw_box.1, hη_le_ε]
      have hwη_a : M.a ≤ w - η := by linarith [hw_box.1, hη_le_ε]
      -- Lower bound `duopolyJn M rL n w` on `[w - η, w]`
      have hJ_bd := duopoly_pow_ratio_bounds M (k := n - 1) (by omega) hrL0 hwη_rL hwη_a (by linarith) hw_cc.2
        hfmin (fun v hv => hf_lo v ⟨le_trans hwη_a hv.1, le_trans hv.2 hw_cc.2⟩)
        (fun v hv => hf_shift w hw_box v hv)
      have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hn2c : n - 1 - 1 = n - 2 := by omega
      have hJ_ge : br_Ah M w / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) ≤ duopolyJn M rL n w := by
        have hFgap : fmin * η ≤ M.F w - M.F (w - η) := by
          rw [M.F_sub_eq_integral hwη_a (by linarith) hw_cc.2]
          have hc' : ∫ _ in (w - η)..w, fmin = fmin * η := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
          rw [← hc']
          exact intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            ((M.hf_cont.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc hwη_a hw_cc.2)).intervalIntegrable)
            (fun v hv => hf_lo v ⟨le_trans hwη_a hv.1, le_trans hv.2 hw_cc.2⟩)
        have hrat_nn : 0 ≤ ((1 - M.F w) / 2 + M.F (w - η)) / br_Ah M w := div_nonneg (by
          linarith [(M.F_mem_Icc hw_cc).2, (M.F_mem_Icc ⟨hwη_a, by linarith [hw_cc.2]⟩).1]) hApos.le
        have hrat_le : ((1 - M.F w) / 2 + M.F (w - η)) / br_Ah M w ≤ 1 - fmin * η := by
          rw [div_le_iff₀ hApos]
          have h1 : br_Ah M w - ((1 - M.F w) / 2 + M.F (w - η)) = M.F w - M.F (w - η) := by unfold br_Ah; ring
          have hle_prod : fmin * η * br_Ah M w ≤ fmin * η :=
            mul_le_of_le_one_right (mul_pos hfmin hη).le hAle1
          linarith only [h1, hFgap, hle_prod]
        have hpow_le := pow_le_pow_left₀ hrat_nn hrat_le (n - 1)
        have h1 := hJ_bd.1; rw [hn1c, hn2c] at h1
        have h2 : br_Ah M w / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) ≤
            ((n : ℝ) - 1) * ∫ v in (w - η)..w, (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 2) :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hApos.le (by positivity))) h1
        have hlo_nn : 0 ≤ ((n : ℝ) - 1) * ∫ v in rL..(w - η), (((1 - M.F w) / 2 + M.F v) / br_Ah M w) ^ (n - 2) := by
          have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
          refine mul_nonneg hn1_nn (intervalIntegral.integral_nonneg hwη_rL fun v hv => pow_nonneg (div_nonneg ?_ hApos.le) _)
          linarith [(M.F_mem_Icc hw_cc).2, (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1, by linarith [hv.2, hw_cc.2]⟩).1]
        unfold duopolyJn
        have hsp := hJ_bd.2.2; rw [hn2c] at hsp
        rw [hsp, mul_add]; linarith only [h2, hlo_nn]
      -- Also `duopolyRofW M rL n w ≤ w`
      have hRw_le : duopolyRofW M rL n w ≤ w := by
        unfold duopolyRofW
        have hnn : 0 ≤ (∫ v in rL..w, ((1 - M.F w) / 2 + M.F v) ^ (n - 1)) / br_Ah M w ^ (n - 1) :=
          div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun v hv => pow_nonneg (by
            linarith [(M.F_mem_Icc hw_cc).2, (br_F_mem_Icc_zero_one M ⟨le_trans hrL0 hv.1, le_trans hv.2 hw_cc.2⟩).1]) _)
            (pow_pos hApos _).le
        linarith
      -- Combine with `2 c ≤ ((1 - F w)/2)/f(w) - w`!
      have hqw_nn : 0 ≤ (1 - M.F w) / 2 := by linarith [(M.F_mem_Icc hw_cc).2]
      have hqw_le : (1 - M.F w) / 2 ≤ 1 / 2 := by linarith [(M.F_mem_Icc hw_cc).1]
      have hshift_err : ((1 - M.F w) / 2) / M.f w - ((1 - M.F w) / 2) / (M.f w + δ_f) ≤ c / 2 := by
        rw [div_sub_div _ _ hfw.ne' (by positivity), div_le_iff₀ (mul_pos hfw (by positivity))]
        have hnum : (1 - M.F w) / 2 * (M.f w + δ_f) - M.f w * ((1 - M.F w) / 2) = (1 - M.F w) / 2 * δ_f := by ring
        rw [hnum]
        have h1 : (1 - M.F w) / 2 * δ_f ≤ (1 / 2) * (c * fmin ^ 2) := mul_le_mul_of_nonneg_right hqw_le hδf.le
        have h2 : fmin ^ 2 ≤ M.f w * (M.f w + δ_f) := by nlinarith only [hfw_ge, hfmin, hδf]
        nlinarith only [h1, h2, hc]
      have htail_err : ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - fmin * η) ^ (n - 1) ≤ c / 2 := by
        have h1 : ((1 - M.F w) / 2) / (M.f w + δ_f) ≤ 1 / (2 * fmin) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hqw_le, hfw_ge, hδf, hqw_nn, hfmin]
        have h2 := mul_le_mul h1 htail (pow_nonneg (by linarith) _) (by positivity)
        have h3 : 1 / (2 * fmin) * (c * fmin) = c / 2 := by field_simp [hfmin.ne']
        linarith only [h2, h3]
      have hpsi_w := hpsi_box w ⟨hw_cc.1, hw_box.2⟩
      have hstep : c ≤ ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) - w := by
        have hid : ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) - w =
            (((1 - M.F w) / 2) / M.f w - w) - (((1 - M.F w) / 2) / M.f w - ((1 - M.F w) / 2) / (M.f w + δ_f)) -
            ((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - fmin * η) ^ (n - 1) := by ring
        linarith only [hid, hpsi_w, hshift_err, htail_err]
      have hmul := mul_le_mul_of_nonneg_left hstep hApos.le
      have hJ_mul := mul_le_mul_of_nonneg_left hJ_ge hqw_nn
      have hRw_mul := mul_le_mul_of_nonneg_right hRw_le hApos.le
      have hrew : br_Ah M w * (((1 - M.F w) / 2) / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1)) - w) =
          (1 - M.F w) / 2 * (br_Ah M w / (M.f w + δ_f) * (1 - (1 - fmin * η) ^ (n - 1))) - w * br_Ah M w := by ring
      linarith only [hmul, hJ_mul, hRw_mul, hrew]
    -- Compare `A(w₂)^n - A(w₁)^n` with `A(r₂)^n - A(w_mid)^n` and conclude `R_H(r₂, w₂) > R_H(rH, w₀)`!
    have hAw1_le : br_Ah M w₁ ≤ br_Ah M w_mid := by
      unfold br_Ah
      have hmono := M.F_strictMonoOn.monotoneOn ⟨(lt_trans hr1_gt_a hw1_in.1).le, hw1_lt1.le⟩
        hw_mid_cc (by dsimp only [w_mid]; linarith [hw1_in.2])
      linarith
    have hAr2_le : br_Ah M r₂ ≤ br_Ah M w₂ := by
      unfold br_Ah
      have := M.F_strictMonoOn.monotoneOn ⟨hr2_gt_a.le, hr2_lt_1.le⟩
        ⟨(lt_trans hr2_gt_a hw2_in.1).le, hw2_lt1.le⟩ hw2_in.1.le
      linarith
    have hA1_pos := br_Ah_pos M (le_trans M.ha0 (lt_trans hr1_gt_a hw1_in.1).le) hw1_lt1.le
    have hpow1_le : br_Ah M w₁ ^ n ≤ br_Ah M w_mid ^ n := pow_le_pow_left₀ hA1_pos.le hAw1_le n
    have hpow1m_le : br_Ah M w₁ ^ (n - 1) ≤ br_Ah M w_mid ^ (n - 1) := pow_le_pow_left₀ hA1_pos.le hAw1_le (n - 1)
    have hpow2_ge : br_Ah M r₂ ^ n ≤ br_Ah M w₂ ^ n := pow_le_pow_left₀ hAr2_pos.le hAr2_le n
    have hfinal_pos : 0 < c * (br_Ah M r₂ ^ n - br_Ah M w_mid ^ n) - 2 * (n : ℝ) * br_Ah M w_mid ^ (n - 1) := by
      have hmul := mul_pos hdom (pow_pos hAr2_pos n)
      have hpow_mid : br_Ah M w_mid ^ n = br_Ah M w_mid * br_Ah M w_mid ^ (n - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      have heq : (c * (1 - ρ₂ ^ n) - 2 / br_Ah M w_mid * ((n : ℝ) * ρ₂ ^ n)) * br_Ah M r₂ ^ n =
          c * (br_Ah M r₂ ^ n - br_Ah M w_mid ^ n) - 2 * (n : ℝ) * br_Ah M w_mid ^ (n - 1) := by
        dsimp [ρ₂]; rw [div_pow]
        field_simp [(pow_pos hAr2_pos n).ne', hAw_mid_pos.ne']
        rw [hpow_mid]; ring
      linarith only [hmul, heq]
    have hgain : duopolyRH_expr M n rH w₀ < duopolyRH_expr M n r₂ w₂ := by
      have h1 : c * (br_Ah M r₂ ^ n - br_Ah M w_mid ^ n) ≤ c * (br_Ah M w₂ ^ n - br_Ah M w₁ ^ n) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
      have h2 : 2 * (n : ℝ) * br_Ah M w₁ ^ (n - 1) ≤ 2 * (n : ℝ) * br_Ah M w_mid ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hpow1m_le (by positivity)
      linarith only [hlow_bd, hup_bd, h1, h2, hfinal_pos]
    -- Package `HasProfitableDeviation` for seller `H` (`rivalIdx Mn`) deviating to `SPA r₂`!
    have hr2_0 : 0 ≤ r₂ := le_trans M.ha0 hr2_gt_a.le
    have hprof_dev : (fun j => if j = rivalIdx Mn then SPA r₂ hr2_0 hr2_lt_1.le
        else duopolySPAProfile Mn rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1 j) =
        duopolySPAProfile Mn rL r₂ hrL0 (by linarith [hrL_small, hr2_lt_1]) hr2_0 hr2_lt_1.le := by
      funext j; unfold duopolySPAProfile
      by_cases hj : j = seller0 Mn
      · subst hj; rw [ite_eq_right (Ne.symm (rivalIdx_ne_seller0 Mn)), ite_eq_left rfl, ite_eq_left rfl]
      · have hMn_m : Mn.m = 2 := hm
        rw [duopoly_eq_rivalIdx hMn_m hj, ite_eq_left rfl, ite_eq_right (rivalIdx_ne_seller0 Mn)]
    have hSR_dev : IsSR Mn (fun j => if j = rivalIdx Mn then SPA r₂ hr2_0 hr2_lt_1.le
        else duopolySPAProfile Mn rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1 j)
        (asymBaseVisit Mn w₂) := by
      rw [hprof_dev]
      exact duopoly_base_isSR_interior M hm hn2 hrL0 (by linarith [hrL_small]) hr2_lt_1
        hw2_in.1 (lt_trans hr2_gt_a hw2_in.1) hw2_lt1 hphi2
    have hrev_dev : sellerRev Mn (SPA r₂ hr2_0 hr2_lt_1.le) (asymBaseVisit Mn w₂) (rivalIdx Mn) =
        duopolyRH_expr M n r₂ w₂ := by
      rw [← br_spa_eq hr2_0 hr2_lt_1.le]
      exact duopolyRH_exact M hm hn2 hr2_0 hr2_lt_1 hw2_in.1.le (lt_trans hr2_gt_a hw2_in.1).le hw2_lt1.le
    refine ⟨rivalIdx Mn, SPA r₂ hr2_0 hr2_lt_1.le, asymBaseVisit Mn w₀, asymBaseVisit Mn w₂, hSR_base, hSR_dev, ?_⟩
    have hAt : duopolySPAProfile Mn rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1 (rivalIdx Mn) =
        SPA rH (le_trans hrL0 hrLH) hrH1 := by
      unfold duopolySPAProfile; rw [ite_eq_right (rivalIdx_ne_seller0 Mn)]
    rw [hAt, hrev_base, hrev_dev]; exact hgain

/-- **Unconditional Large-`n` Duopoly SPA Impossibility when `M.a = 0` (`thm_duopoly_uncond_a0`)**:
Immediate corollary of `thm_duopoly_uncond_part1`, since `M.a = 0` implies `M.psi 0 = -1/(2 f(0)) < 0`. -/
theorem thm_duopoly_uncond_a0 (M : Market) (hm : M.m = 2) (ha0 : M.a = 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (rL rH : ℝ) (hrL0 : 0 ≤ rL) (hrLH : rL ≤ rH) (hrH1 : rH ≤ 1),
      HasProfitableDeviation (M.br_atN n)
        (duopolySPAProfile (M.br_atN n) rL rH hrL0 (le_trans hrLH hrH1) (le_trans hrL0 hrLH) hrH1) := by
  apply thm_duopoly_uncond_part1 M hm
  unfold Market.psi
  rw [hm, M.hF_a, ha0]
  have hf0 : 0 < M.f 0 := by
    have h := M.hf_pos M.a (left_mem_Icc.mpr M.ha1.le)
    rwa [ha0] at h
  push_cast; simp only [sub_zero, zero_sub, neg_lt_zero]; positivity

/-! #### Block 5D: Unconditional Large-`n` Binding-Reserve Duopoly SPA Impossibility (`0 < a`, `ψ₂(a) ≠ 0`) -/

/-- **Unconditional Large-`n` Duopoly SPA Impossibility, Part 2 (`thm_duopoly_uncond_part2`)**:
Under Assumption 1 alone (`M.m = 2`), if `0 < M.a` and `M.psi M.a ≠ 0`, then there exists `N₀`
such that for EVERY `n ≥ N₀` and EVERY binding pure-SPA profile `(SPA(rL), SPA(rH))` with
`M.a ≤ rL ≤ rH ≤ 1`, there exists a strictly profitable unilateral deviation in `HierarchicalMech`! -/
theorem thm_duopoly_uncond_part2 (M : Market) (hm : M.m = 2) (ha_pos : 0 < M.a) (hpsi_ne : M.psi M.a ≠ 0) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (rL rH : ℝ) (hrLa : M.a ≤ rL) (hrLH : rL ≤ rH) (hrH1 : rH ≤ 1),
      HasProfitableDeviation (M.br_atN n)
        (duopolySPAProfile (M.br_atN n) rL rH (le_trans M.ha0 hrLa)
          (le_trans hrLH hrH1) (le_trans M.ha0 (le_trans hrLa hrLH)) hrH1) := by
  rcases lt_or_gt_of_ne hpsi_ne with hneg | hpos
  · obtain ⟨N₀, hN₀⟩ := thm_duopoly_uncond_part1 M hm hneg
    exact ⟨N₀, fun n hn rL rH hrLa hrLH hrH1 => hN₀ n hn rL rH (le_trans M.ha0 hrLa) hrLH hrH1⟩
  · -- Case `0 < M.psi M.a`, i.e., `1 / (2 * M.f M.a) < M.a`!
    obtain ⟨fmin, hfmin, hf_lo⟩ := M.exists_f_min
    obtain ⟨v_max, _, hf_max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr M.ha1.le) M.hf_cont
    have hfa : 0 < M.f M.a := M.hf_pos M.a (left_mem_Icc.mpr M.ha1.le)
    have hinv_lt : 1 / (2 * M.a) < M.f M.a := by
      unfold Market.psi at hpos; rw [hm, M.hF_a] at hpos; push_cast at hpos
      rw [sub_zero, sub_pos, div_lt_iff₀ (by positivity)] at hpos
      rw [div_lt_iff₀ (by positivity)]; linarith
    set f_lo := (M.f M.a + 1 / (2 * M.a)) / 2
    have hflo_pos : 0 < f_lo := by dsimp [f_lo]; positivity
    have hflo_lt : f_lo < M.f M.a := by dsimp [f_lo]; linarith
    have hinv_flo : 1 / (2 * f_lo) < M.a := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / (2 * M.a) < f_lo := by dsimp [f_lo]; linarith
      have := (div_lt_iff₀ (by positivity : 0 < 2 * M.a)).mp h1; linarith
    obtain ⟨δ₁, hδ₁, hf_near⟩ :=
      Metric.continuousWithinAt_iff.mp (M.hf_cont M.a (left_mem_Icc.mpr M.ha1.le)) (M.f M.a - f_lo) (by linarith)
    set δ := min ((1 - M.a) / 3) (δ₁ / 3)
    have hδ : 0 < δ := lt_min (by linarith [M.ha1]) (by positivity)
    have h2δ_lt1 : M.a + 2 * δ < 1 := by linarith [min_le_left ((1 - M.a) / 3) (δ₁ / 3)]
    have hf_box : ∀ v ∈ Icc M.a (M.a + 2 * δ), f_lo ≤ M.f v := by
      intro v hv
      have hd : dist v M.a < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
        linarith [hv.2, min_le_right ((1 - M.a) / 3) (δ₁ / 3)]
      have h := hf_near ⟨hv.1, by linarith [hv.2, h2δ_lt1]⟩ hd
      rw [Real.dist_eq, abs_lt] at h; linarith
    obtain ⟨N₁, hN₁⟩ := thm_duopoly_compact M hm hδ
    have hgap_lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * fmin)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hfmin)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (Filter.Eventually.and (eventually_ge_atTop 3) (hgap_lim.eventually (Iio_mem_nhds hδ)))
    refine ⟨max N₁ N₂, fun n hn rL rH hrLa hrLH hrH1 => ?_⟩
    by_cases hH_big : M.a + δ ≤ rH
    · exact hN₁ n (le_trans (le_max_left _ _) hn) rL rH (le_trans M.ha0 hrLa) hrLH hrH1 hH_big
    · push Not at hH_big
      obtain ⟨hn3, hgap⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
      have hn2 : 2 ≤ n := by omega
      by_cases heq : rL = rH
      · have hfail := duopoly_eq_reserves_fails M hm hn2 (lt_of_lt_of_le ha_pos (le_trans hrLa hrLH))
          (le_trans hrLa hrLH) hrH1
        have hprof : duopolySPAProfile (M.br_atN n) rL rH (le_trans M.ha0 hrLa) (le_trans hrLH hrH1)
            (le_trans M.ha0 (le_trans hrLa hrLH)) hrH1 =
            duopolySPAProfile (M.br_atN n) rH rH (lt_of_lt_of_le ha_pos (le_trans hrLa hrLH)).le hrH1
              (lt_of_lt_of_le ha_pos (le_trans hrLa hrLH)).le hrH1 := by
          funext j; unfold duopolySPAProfile; split_ifs <;> simp [heq]
        rwa [hprof]
      · have hrLt : rL < rH := lt_of_le_of_ne hrLH heq
        have haH : M.a < rH := lt_of_le_of_lt hrLa hrLt
        rcases duopoly_exists_cutoff_or_dev M hm hn2 (le_trans M.ha0 hrLa) hrLt haH hrH1 hfmin hf_lo with
          hdev | ⟨hrH_lt1, w, hw_oo, hw_phi, _, hw_bd⟩
        · exact hdev
        · have hw_lt : w < M.a + 2 * δ := by linarith [hw_bd hrLa, hgap, hH_big]
          have hwa : M.a < w := lt_trans haH hw_oo.1
          have hApos := br_Ah_pos M (le_trans M.ha0 hwa.le) hw_oo.2.le
          have hJ_bd := duopoly_pow_ratio_bounds M (k := n - 1) (by omega) (le_trans M.ha0 hrLa) le_rfl
            hrLa (lt_trans hrLt hw_oo.1).le hw_oo.2.le hflo_pos
            (fun v hv => hf_box v ⟨le_trans hrLa hv.1, by linarith [hv.2, hw_lt]⟩)
            (fun v hv => hf_max ⟨le_trans hrLa hv.1, le_trans hv.2 hw_oo.2.le⟩)
          have hn1c : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          have hn2c : n - 1 - 1 = n - 2 := by omega
          have hJ_le : duopolyJn M rL n w ≤ br_Ah M w / f_lo := by
            have h1 := hJ_bd.2.1; rw [hn1c, hn2c] at h1
            have hrat_nn : 0 ≤ ((1 - M.F w) / 2 + M.F rL) / br_Ah M w := div_nonneg (by
              linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2, (M.F_mem_Icc ⟨hrLa, (lt_trans hrLt hrH_lt1).le⟩).1]) hApos.le
            have h2 : 1 - (((1 - M.F w) / 2 + M.F rL) / br_Ah M w) ^ (n - 1) ≤ 1 := by linarith [pow_nonneg hrat_nn (n - 1)]
            unfold duopolyJn
            exact le_trans h1 (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (div_nonneg hApos.le hflo_pos.le))
          have hqw_le : (1 - M.F w) / 2 ≤ 1 / 2 := by linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).1]
          have hqw_nn : 0 ≤ (1 - M.F w) / 2 := by linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2]
          have hneg_num : ((1 - M.F w) / 2) * duopolyJn M rL n w < rH * br_Ah M w := by
            have h1 : ((1 - M.F w) / 2) * duopolyJn M rL n w ≤ (1 / 2) * (br_Ah M w / f_lo) :=
              mul_le_mul hqw_le hJ_le (by
                unfold duopolyJn
                have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
                have hn1_nn : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
                exact mul_nonneg hn1_nn (intervalIntegral.integral_nonneg (lt_trans hrLt hw_oo.1).le fun v hv =>
                  pow_nonneg (div_nonneg (by
                    linarith [(M.F_mem_Icc ⟨hwa.le, hw_oo.2.le⟩).2,
                      (br_F_mem_Icc_zero_one M ⟨le_trans (le_trans M.ha0 hrLa) hv.1, le_trans hv.2 hw_oo.2.le⟩).1]) hApos.le) _))
                (by norm_num)
            have h2 : (1 / 2) * (br_Ah M w / f_lo) = br_Ah M w * (1 / (2 * f_lo)) := by ring
            have h3 : br_Ah M w * (1 / (2 * f_lo)) < br_Ah M w * M.a := mul_lt_mul_of_pos_left hinv_flo hApos
            have h4 : br_Ah M w * M.a < rH * br_Ah M w := by rw [mul_comm rH]; exact mul_lt_mul_of_pos_left haH hApos
            linarith only [h1, h2, h3, h4]
          exact ((prop_dRH_exact M hm hn2 (le_trans M.ha0 hrLa) hrLt hrH_lt1 hw_oo.1 hwa hw_oo.2 hw_phi).2.1 hneg_num).2

end Section5

end AuctionCompetition
