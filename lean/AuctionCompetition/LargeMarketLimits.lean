import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Cournot
import AuctionCompetition.CoveredMarkets
import AuctionCompetition.BindingReserves
import AuctionCompetition.Integration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Order.LiminfLimsup

/-!
# Large-Market Limits: Fixed-`m` Exponential Rate and McAfee / Peters–Severinov Competitive Limit

Formalizes:
1. **Bottom-Boundary Bound** (`lem_bottom_boundary_bound` — Lemma S5.1 / Appendix D Lemma D.3):
   For any market with `a = 0`, any rival reserve `ρ ∈ [0, 1)`, and any anonymous BIC single-unit
   deviation (`BICDeviation M ρ`) with `q0 ≤ q_ρ`, bounds `R₁ - R*(ρ)` in terms of `E(q0)`,
   Border slack `B ≥ 0`, and the Cournot integrals. Also proves `bicDeviation_of_isSR` embedding
   every hierarchical mechanism `mech` and `IsSR` continuation `θ` into `BICDeviation M ρ` with
   `B = 0` and exact `pathRev = sellerRev`.
2. **Fixed-`m` Large-`n` Exponential Rate** (`thm_eps_zero_bic_upper`, `thm_eps_zero_smooth_upper`,
   `thm_eps_rho_bic_upper`, `thm_eps_zero_rate_at_zero`, `thm_eps_zero_rate` — Theorem S5.2 /
   main-paper Theorem 7(i)):
   - At `ρ = 0`: `ε_n^BIC(0) ≤ n * A(v_m*)^(n - 1)` for all `n ≥ 2`, and under `SmoothMarket`,
     `ε_n^BIC(0) ≤ C * A(v_m*)^n` (hence `ε_n(0) ≤ C * A(v_m*)^n`) for `C` independent of `n`.
   - For any sequence `ρ_n ∈ [0, 1)` with `ρ_n → 0`:
     `ε_n^BIC(ρ_n) ≤ n * (1 + ρ_n) * (1 - q_*(ρ_n))^(n - 1)` and exact exponential rate
     `Tendsto (fun n => (1 / (n : ℝ)) * Real.log (ε_n(ρ_n))) atTop (𝓝 (Real.log (A(v_m*))))`
     (and identically for `ε_n^BIC(ρ_n)`), via explicit pure reserve increases `SPA(r₁)` with
     `IsSR` continuations `cutoffGtVisit`.
3. **McAfee / Peters–Severinov Competitive Limit** (`mcafee_bic_master_rate`, `thm_mcafee_limit`
   — Theorem `thm:mcafee_limit` / main-paper Theorem 7(iii)):
   - **Part (i)** (Covered market `a > 0`): Under `SmoothMarket`, for every
     `m ≥ max 2 (max (mCurv SM) (mCov SM ha))` and every `n ≥ 2`, `SPA(ρ*)^m` is an exact
     equilibrium against both hierarchical and arbitrary anonymous BIC deviations, with
     `m * ρ*(m, n) → λ * a` as `m, n → ∞, n / m → λ > 0`.
   - **Part (ii)** (Uncovered market `a = 0`): Under `SmoothMarket`, proves the master inequality
     `R₁ - R*(0) ≤ C(F) * (n * (n - 1) / m^5) * A(v_m*)^(n - 2)` for every
     `m ≥ max 2 (2 * mCurv SM)`, `n ≥ 2`, and every `D : BICDeviation M 0` (with `C(F)` depending
     only on `(fMin, fMax)`), deducing along `m, n → ∞, n / m → λ > 0`:
     - `limsup (m^3 * ε^BIC) ≤ C(F) * λ^2 * exp(-λ)`,
     - `liminf (m^3 * ε^hier) ≥ (2 * λ^2 * exp(-λ)) / (3 * f(0))` (via explicit `SPA(r₁)`
       inducing `t0 = 1/m - 2/m²` and `IsSR` continuation), and
     - baseline revenue `R*(0) → λ^2 * ∫ z in 0..1, z * P(z) * exp(-λ * z) dz > 0`.
-/

open MeasureTheory Set Filter Topology

namespace AuctionCompetition

/-! ### Section 1: Market Parametrization, Density Bounds, and Cournot Root -/

section MarketParam

/-- Replace both `m` and `n` in a `Market`, preserving `(a, F, f)`. -/
def Market.withMN (M : Market) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : Market where
  m := m
  n := n
  hm := hm
  hn := hn
  a := M.a
  ha0 := M.ha0
  ha1 := M.ha1
  F := M.F
  f := M.f
  hF_a := M.hF_a
  hF_1 := M.hF_1
  hF_below := M.hF_below
  hf_below := M.hf_below
  hf_cont := M.hf_cont
  hf_pos := M.hf_pos
  hF_deriv_within := M.hF_deriv_within
  hF_deriv_open := M.hF_deriv_open

/-- Replace both `m` and `n` in a `SmoothMarket`, preserving `(a, F, f, f')`. -/
def SmoothMarket.withMN (SM : SmoothMarket) (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    SmoothMarket where
  toMarket := SM.toMarket.withMN m n hm hn
  f' := SM.f'
  hf'_cont := SM.hf'_cont
  hf_deriv_within := SM.hf_deriv_within
  hf_deriv_open := SM.hf_deriv_open

/-- Transport an `InverseDemand` across `(m, n)` since `(a, F, f)` is unchanged. -/
def Market.InverseDemand.withMN {M : Market} (P : M.InverseDemand)
    (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : (M.withMN m n hm hn).InverseDemand where
  P := P.P
  hP_mem := P.hP_mem
  hP_right := P.hP_right
  hP_left := P.hP_left
  hP_zero := P.hP_zero
  hP_one := P.hP_one
  hP_cont := P.hP_cont
  hP_strictAnti := P.hP_strictAnti
  hP_deriv_open := P.hP_deriv_open
  hP_deriv_within := P.hP_deriv_within

/-- Transport an `InverseDemand` across `Market.withBuyers`. -/
def Market.InverseDemand.withBuyers {M : Market} (P : M.InverseDemand)
    (n : ℕ) (hn : 2 ≤ n) : (M.withBuyers n hn).InverseDemand where
  P := P.P
  hP_mem := P.hP_mem
  hP_right := P.hP_right
  hP_left := P.hP_left
  hP_zero := P.hP_zero
  hP_one := P.hP_one
  hP_cont := P.hP_cont
  hP_strictAnti := P.hP_strictAnti
  hP_deriv_open := P.hP_deriv_open
  hP_deriv_within := P.hP_deriv_within

/-- Minimum of `M.f` on `[M.a, 1]`. -/
noncomputable def fMin (M : Market) : ℝ := sInf (M.f '' Icc M.a 1)

/-- Maximum of `M.f` on `[M.a, 1]`. -/
noncomputable def fMax (M : Market) : ℝ := sSup (M.f '' Icc M.a 1)

lemma fMin_pos (M : Market) : 0 < fMin M := by
  have hne : (Icc M.a 1).Nonempty := ⟨M.a, left_mem_Icc.mpr M.ha1.le⟩
  obtain ⟨v₀, hv₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne M.hf_cont
  have hle : M.f v₀ ≤ fMin M := le_csInf (hne.image M.f) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv)
  exact lt_of_lt_of_le (M.hf_pos v₀ hv₀) hle

lemma fMin_le_f (M : Market) {v : ℝ} (hv : v ∈ Icc M.a 1) : fMin M ≤ M.f v := by
  have hne : (Icc M.a 1).Nonempty := ⟨M.a, left_mem_Icc.mpr M.ha1.le⟩
  obtain ⟨v₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hne M.hf_cont
  have hbdd : BddBelow (M.f '' Icc M.a 1) := ⟨M.f v₀, by rintro _ ⟨u, hu, rfl⟩; exact hmin hu⟩
  exact csInf_le hbdd ⟨v, hv, rfl⟩

lemma f_le_fMax (M : Market) {v : ℝ} (hv : v ∈ Icc M.a 1) : M.f v ≤ fMax M := by
  have hne : (Icc M.a 1).Nonempty := ⟨M.a, left_mem_Icc.mpr M.ha1.le⟩
  obtain ⟨v₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne M.hf_cont
  have hbdd : BddAbove (M.f '' Icc M.a 1) := ⟨M.f v₀, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  exact le_csSup hbdd ⟨v, hv, rfl⟩

lemma fMin_le_fMax (M : Market) : fMin M ≤ fMax M :=
  (fMin_le_f M (left_mem_Icc.mpr M.ha1.le)).trans (f_le_fMax M (left_mem_Icc.mpr M.ha1.le))

lemma fMax_pos (M : Market) : 0 < fMax M := lt_of_lt_of_le (fMin_pos M) (fMin_le_fMax M)

lemma curvatureE_continuousOn (SM : SmoothMarket) :
    ContinuousOn (curvatureE SM) (Icc SM.a 1) := by
  unfold curvatureE
  refine ((continuousOn_const.sub SM.toMarket.F_continuousOn).mul SM.hf'_cont).neg.div
    (SM.hf_cont.pow 2) ?_
  intro v hv
  exact pow_ne_zero 2 (SM.hf_pos v hv).ne'

/-- Supremum of curvature `E(v)` over `[a, 1]`. -/
noncomputable def eSup (SM : SmoothMarket) : ℝ := sSup (curvatureE SM '' Icc SM.a 1)

lemma curvatureE_le_eSup (SM : SmoothMarket) {v : ℝ} (hv : v ∈ Icc SM.a 1) :
    curvatureE SM v ≤ eSup SM := by
  have hne : (Icc SM.a 1).Nonempty := ⟨SM.a, left_mem_Icc.mpr SM.ha1.le⟩
  obtain ⟨v₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne (curvatureE_continuousOn SM)
  have hbdd : BddAbove (curvatureE SM '' Icc SM.a 1) :=
    ⟨curvatureE SM v₀, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩
  exact le_csSup hbdd ⟨v, hv, rfl⟩

/-- Curvature threshold `m̄_curv(F) = max(1, ⌈sup E - 1⌉)`. -/
noncomputable def mCurv (SM : SmoothMarket) : ℕ := max 1 (Nat.ceil (eSup SM - 1))

/-- Coverage threshold `m̄_cov(F) = ⌈1 / (a * f(a))⌉` (for `a > 0`). -/
noncomputable def mCov (SM : SmoothMarket) : ℕ := Nat.ceil (1 / (SM.a * SM.f SM.a))

/-- Exact derivative of Cournot marginal revenue `ψ_m` under `SmoothMarket`:
`ψ_m'(v) = (m + 1 - E(v)) / m`. -/
lemma smooth_psi_hasDerivAt (SM : SmoothMarket) {v : ℝ} (hv : v ∈ Ioo SM.a 1) :
    HasDerivAt SM.toMarket.psi (((SM.m : ℝ) + 1 - curvatureE SM v) / (SM.m : ℝ)) v := by
  have hv_icc : v ∈ Icc SM.a 1 := Ioo_subset_Icc_self hv
  have hF : HasDerivAt SM.F (SM.f v) v := SM.hF_deriv_open v hv
  have hf : HasDerivAt SM.f (SM.f' v) v := SM.hf_deriv_open v hv
  have hnum : HasDerivAt (fun u => 1 - SM.F u) (-SM.f v) v := hF.const_sub 1
  have hden : HasDerivAt (fun u => (SM.m : ℝ) * SM.f u) ((SM.m : ℝ) * SM.f' v) v :=
    hf.const_mul (SM.m : ℝ)
  have hden_ne : (SM.m : ℝ) * SM.f v ≠ 0 :=
    mul_ne_zero SM.toMarket.m_pos_real.ne' (SM.hf_pos v hv_icc).ne'
  have hq : HasDerivAt (fun u => u - (1 - SM.F u) / ((SM.m : ℝ) * SM.f u))
      (1 - ((-SM.f v) * ((SM.m : ℝ) * SM.f v) - (1 - SM.F v) * ((SM.m : ℝ) * SM.f' v)) /
        ((SM.m : ℝ) * SM.f v) ^ 2) v :=
    (hasDerivAt_id v).sub (hnum.div hden hden_ne)
  have hderiv_eq :
      1 - ((-SM.f v) * ((SM.m : ℝ) * SM.f v) - (1 - SM.F v) * ((SM.m : ℝ) * SM.f' v)) /
        ((SM.m : ℝ) * SM.f v) ^ 2 =
      ((SM.m : ℝ) + 1 - curvatureE SM v) / (SM.m : ℝ) := by
    unfold curvatureE
    have hm_ne : (SM.m : ℝ) ≠ 0 := SM.toMarket.m_pos_real.ne'
    have hf_ne : SM.f v ≠ 0 := (SM.hf_pos v hv_icc).ne'
    field_simp [hm_ne, hf_ne]
    ring
  rw [hderiv_eq] at hq
  exact hq

lemma smooth_psi_monotoneOn_of_ge_mCurv (SM : SmoothMarket) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : mCurv SM ≤ m) :
    MonotoneOn (SM.withMN m n hm hn).toMarket.psi (Icc SM.a 1) := by
  let SM' := SM.withMN m n hm hn
  apply monotoneOn_of_deriv_nonneg (convex_Icc SM.a 1)
  · exact cm_psi_continuousOn SM'.toMarket
  · intro v hv
    rw [interior_Icc] at hv
    exact (smooth_psi_hasDerivAt SM' hv).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [interior_Icc] at hv
    rw [(smooth_psi_hasDerivAt SM' hv).deriv]
    have hE : curvatureE SM' v ≤ eSup SM := curvatureE_le_eSup SM (Ioo_subset_Icc_self hv)
    have hceil : eSup SM - 1 ≤ (m : ℝ) := by
      have h1 : Nat.ceil (eSup SM - 1) ≤ m := le_trans (le_max_right _ _) hmc
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hm_pos : (0 : ℝ) < (SM'.m : ℝ) := SM'.toMarket.m_pos_real
    exact div_nonneg (by change 0 ≤ (m : ℝ) + 1 - curvatureE SM' v; linarith) hm_pos.le

lemma smooth_psi_deriv_ge_half_of_ge_two_mCurv (SM : SmoothMarket) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : 2 * mCurv SM ≤ m) {v : ℝ} (hv : v ∈ Ioo SM.a 1) :
    (1 / 2 : ℝ) ≤ (((m : ℝ) + 1 - curvatureE (SM.withMN m n hm hn) v) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hm
  have hE : curvatureE (SM.withMN m n hm hn) v ≤ eSup SM :=
    curvatureE_le_eSup SM (Ioo_subset_Icc_self hv)
  have hceil : 2 * (eSup SM - 1) ≤ (m : ℝ) := by
    have h1 : 2 * Nat.ceil (eSup SM - 1) ≤ m :=
      le_trans (Nat.mul_le_mul_left 2 (le_max_right _ _)) hmc
    have h2 : eSup SM - 1 ≤ (Nat.ceil (eSup SM - 1) : ℝ) := Nat.le_ceil _
    have h3 : (2 * Nat.ceil (eSup SM - 1) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  rw [div_le_div_iff₀ two_pos hm_pos]
  linarith

/-- Symmetric traffic under `SPA(ρ)^m`: `q_ρ = (1 - F(max ρ a)) / m`. -/
noncomputable def qRhoM (M : Market) (ρ : ℝ) : ℝ :=
  (1 - M.F (max ρ M.a)) / (M.m : ℝ)

lemma qRhoM_zero_of_a_zero (M : Market) (ha : M.a = 0) :
    qRhoM M 0 = 1 / (M.m : ℝ) := by
  unfold qRhoM; rw [ha, max_self, ← ha, M.hF_a, sub_zero]

lemma qRhoM_pos (M : Market) {ρ : ℝ} (hρ1 : ρ < 1) : 0 < qRhoM M ρ := by
  unfold qRhoM
  have hmax_lt1 : max ρ M.a < 1 := max_lt hρ1 M.ha1
  have hF_lt1 : M.F (max ρ M.a) < 1 := by
    rw [← M.hF_1]
    exact M.F_strictMonoOn ⟨le_max_right _ _, hmax_lt1.le⟩ (right_mem_Icc.mpr M.ha1.le) hmax_lt1
  exact div_pos (sub_pos.mpr hF_lt1) M.m_pos_real

lemma qRhoM_le_inv_m (M : Market) {ρ : ℝ} (hρ1 : ρ ≤ 1) : qRhoM M ρ ≤ 1 / (M.m : ℝ) := by
  unfold qRhoM
  have hF_nn : 0 ≤ M.F (max ρ M.a) := (M.F_mem_Icc ⟨le_max_right _ _, max_le hρ1 M.ha1.le⟩).1
  exact div_le_div_of_nonneg_right (by linarith) M.m_pos_real.le

lemma qRhoM_le_one (M : Market) {ρ : ℝ} (hρ1 : ρ ≤ 1) : qRhoM M ρ ≤ 1 :=
  (qRhoM_le_inv_m M hρ1).trans (inv_m_le_one M)

/-- Lower Cournot root `v_m* = inf {v ∈ [a, 1] | 0 ≤ ψ_m(v)}`. -/
noncomputable def vStar (M : Market) : ℝ := sInf {v ∈ Icc M.a 1 | 0 ≤ M.psi v}

/-- Cournot root quantity `q* = (1 - F(v_m*)) / m`. -/
noncomputable def qStarM (M : Market) : ℝ := (1 - M.F (vStar M)) / (M.m : ℝ)

/-- Reserve-shifted Cournot cutoff `q_*(ρ) = sup {q ∈ [0, q_ρ] | ρ ≤ MR(m * q)}`. -/
noncomputable def qStarRho (M : Market) (P : M.InverseDemand) (ρ : ℝ) : ℝ :=
  sSup {q ∈ Icc (0 : ℝ) (qRhoM M ρ) | ρ ≤ MR M P ((M.m : ℝ) * q)}

lemma psi_zero_neg_of_a_zero (M : Market) (ha : M.a = 0) : M.psi 0 < 0 := by
  unfold Market.psi
  have hFa : M.F 0 = 0 := by simpa [ha] using M.hF_a
  have hf0 : 0 < M.f 0 := by simpa [ha] using M.hf_pos M.a (left_mem_Icc.mpr M.ha1.le)
  rw [hFa, sub_zero, zero_sub]
  have : 0 < 1 / ((M.m : ℝ) * M.f 0) := div_pos one_pos (mul_pos M.m_pos_real hf0)
  linarith

lemma psi_one_eq_one (M : Market) : M.psi 1 = 1 := by
  unfold Market.psi; rw [M.hF_1, sub_self, zero_div, sub_zero]

lemma vStar_spec (M : Market) (ha : M.a = 0) (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) :
    vStar M ∈ Ioo (0 : ℝ) 1 ∧ M.psi (vStar M) = 0 ∧
    (∀ v ∈ Ico (0 : ℝ) (vStar M), M.psi v < 0) ∧
    (∀ v ∈ Icc (vStar M) 1, 0 ≤ M.psi v) := by
  let S : Set ℝ := {v ∈ Icc M.a 1 | 0 ≤ M.psi v}
  have hcont : ContinuousOn M.psi (Icc 0 1) := by rw [← ha]; exact cm_psi_continuousOn M
  have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr M.ha1.le, by rw [psi_one_eq_one]; exact zero_le_one⟩
  have hne : S.Nonempty := ⟨1, h1S⟩
  have hbdd : BddBelow S := ⟨0, fun v hv => by have h1 := hv.1.1; rwa [ha] at h1⟩
  have hS_closed : IsClosed S := by
    have hpre : S = (Icc M.a 1) ∩ M.psi ⁻¹' Ici 0 := by ext v; simp [S]
    rw [hpre]
    have hcont' : ContinuousOn M.psi (Icc M.a 1) := cm_psi_continuousOn M
    exact hcont'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hvS : vStar M ∈ S := hS_closed.csInf_mem hne hbdd
  have hv_mem : vStar M ∈ Icc (0 : ℝ) 1 := by simpa [ha] using hvS.1
  have hv_pos : 0 < vStar M := by
    refine lt_of_le_of_ne hv_mem.1 ?_
    intro h0
    have := hvS.2
    rw [← h0] at this
    linarith [psi_zero_neg_of_a_zero M ha]
  have hv_lt1 : vStar M < 1 := by
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont
      ⟨(psi_zero_neg_of_a_zero M ha).le, by rw [psi_one_eq_one]; exact zero_le_one⟩
    have hw_lt1 : w < 1 := lt_of_le_of_ne hw.2 fun h1 => by
      rw [h1, psi_one_eq_one] at hw0; norm_num at hw0
    have hwS : w ∈ S := ⟨by simpa [ha] using hw, hw0.ge⟩
    exact lt_of_le_of_lt (csInf_le hbdd hwS) hw_lt1
  have hv_zero : M.psi (vStar M) = 0 := by
    refine le_antisymm ?_ hvS.2
    by_contra hpos; push Not at hpos
    have hca : ContinuousAt M.psi (vStar M) := hcont.continuousAt (Icc_mem_nhds hv_pos hv_lt1)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca (M.psi (vStar M) / 2) (half_pos hpos)
    let u := max 0 (vStar M - δ / 2)
    have hu_lt : u < vStar M := max_lt hv_pos (by linarith)
    have hu_mem : u ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, hu_lt.le.trans hv_lt1.le⟩
    have hdist : dist u (vStar M) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
      have : vStar M - δ / 2 ≤ u := le_max_right _ _
      linarith
    have hval := hball hdist
    rw [Real.dist_eq, abs_lt] at hval
    have huS : u ∈ S := ⟨by simpa [ha] using hu_mem, by linarith [hval.1]⟩
    exact not_lt.mpr (csInf_le hbdd huS) hu_lt
  refine ⟨⟨hv_pos, hv_lt1⟩, hv_zero, ?_, ?_⟩
  · intro v hv
    by_contra hge; push Not at hge
    have hvS' : v ∈ S := ⟨by rw [ha]; exact ⟨hv.1, hv.2.le.trans hv_lt1.le⟩, hge⟩
    exact not_lt.mpr (csInf_le hbdd hvS') hv.2
  · intro v hv
    rw [← hv_zero]
    exact hpsi_mono hv_mem ⟨hv_pos.le.trans hv.1, hv.2⟩ hv.1

lemma qStarM_spec (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) :
    qStarM M ∈ Ioo (0 : ℝ) (1 / (M.m : ℝ)) ∧
    1 - qStarM M = M.A (vStar M) ∧
    M.A (vStar M) ∈ Ioo (0 : ℝ) 1 ∧
    MR M P ((M.m : ℝ) * qStarM M) = 0 ∧
    (∀ q ∈ Icc (0 : ℝ) (qStarM M), 0 ≤ MR M P ((M.m : ℝ) * q)) ∧
    (∀ q ∈ Ioc (qStarM M) (1 / (M.m : ℝ)), MR M P ((M.m : ℝ) * q) < 0) := by
  obtain ⟨hv_ioo, hv0, hneg, hnn⟩ := vStar_spec M ha hpsi_mono
  have hv_icc : vStar M ∈ Icc M.a 1 := by rw [ha]; exact Ioo_subset_Icc_self hv_ioo
  have hF_ioo : M.F (vStar M) ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rw [← M.hF_a]; exact M.F_strictMonoOn (left_mem_Icc.mpr M.ha1.le) hv_icc (by rw [ha]; exact hv_ioo.1)
    · rw [← M.hF_1]; exact M.F_strictMonoOn hv_icc (right_mem_Icc.mpr M.ha1.le) hv_ioo.2
  have hq_ioo : qStarM M ∈ Ioo (0 : ℝ) (1 / (M.m : ℝ)) := by
    unfold qStarM
    exact ⟨div_pos (sub_pos.mpr hF_ioo.2) M.m_pos_real,
           div_lt_div_of_pos_right (by linarith [hF_ioo.1]) M.m_pos_real⟩
  have h1q : 1 - qStarM M = M.A (vStar M) := by unfold qStarM Market.A; ring
  have hA_ioo : M.A (vStar M) ∈ Ioo (0 : ℝ) 1 := by
    rw [← h1q]
    exact ⟨by linarith [hq_ioo.2, inv_m_le_one M], by linarith [hq_ioo.1]⟩
  have hmq : (M.m : ℝ) * qStarM M = 1 - M.F (vStar M) := by
    unfold qStarM; field_simp [M.m_pos_real.ne']
  have hP_q : P.P ((M.m : ℝ) * qStarM M) = vStar M := by rw [hmq, P.hP_left _ hv_icc]
  have hMR0 : MR M P ((M.m : ℝ) * qStarM M) = 0 := by unfold MR; rw [hP_q, hv0]
  refine ⟨hq_ioo, h1q, hA_ioo, hMR0, ?_, ?_⟩
  · intro q hq
    have hmq_mem : (M.m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg M.m_pos_real.le hq.1, by
        have := hq.2.trans hq_ioo.2.le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
    have hP_ge : vStar M ≤ P.P ((M.m : ℝ) * q) := by
      rw [← hP_q]
      exact P.hP_strictAnti.antitoneOn hmq_mem
        ⟨mul_nonneg M.m_pos_real.le hq_ioo.1.le, by
          have := hq_ioo.2.le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        (mul_le_mul_of_nonneg_left hq.2 M.m_pos_real.le)
    exact hnn _ ⟨hP_ge, (P.hP_mem _ hmq_mem).2⟩
  · intro q hq
    have hmq_mem : (M.m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg M.m_pos_real.le (hq_ioo.1.le.trans hq.1.le), by
        have := hq.2; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
    have hP_lt : P.P ((M.m : ℝ) * q) < vStar M := by
      rw [← hP_q]
      exact P.hP_strictAnti
        ⟨mul_nonneg M.m_pos_real.le hq_ioo.1.le, by
          have := hq_ioo.2.le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        hmq_mem (mul_lt_mul_of_pos_left hq.1 M.m_pos_real)
    exact hneg _ ⟨by rw [← ha]; exact (P.hP_mem _ hmq_mem).1, hP_lt⟩

lemma psi_lt_self_of_lt_one (M : Market) {ρ : ℝ} (hρa : M.a ≤ ρ) (hρ1 : ρ < 1) :
    M.psi ρ < ρ := by
  unfold Market.psi
  have hF_lt1 : M.F ρ < 1 := by
    rw [← M.hF_1]; exact M.F_strictMonoOn ⟨hρa, hρ1.le⟩ (right_mem_Icc.mpr M.ha1.le) hρ1
  have hpos : 0 < (1 - M.F ρ) / ((M.m : ℝ) * M.f ρ) :=
    div_pos (sub_pos.mpr hF_lt1) (mul_pos M.m_pos_real (M.hf_pos ρ ⟨hρa, hρ1.le⟩))
  linarith

lemma qStarRho_spec (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    qStarRho M P ρ ∈ Ioo (0 : ℝ) (qRhoM M ρ) ∧
    MR M P ((M.m : ℝ) * qStarRho M P ρ) = ρ ∧
    (∀ q ∈ Icc (0 : ℝ) (qStarRho M P ρ), ρ ≤ MR M P ((M.m : ℝ) * q)) ∧
    (∀ q ∈ Ioc (qStarRho M P ρ) (qRhoM M ρ), MR M P ((M.m : ℝ) * q) < ρ) := by
  have hqρ_pos : 0 < qRhoM M ρ := qRhoM_pos M hρ1
  have hqρ_le : qRhoM M ρ ≤ 1 / (M.m : ℝ) := qRhoM_le_inv_m M hρ1.le
  have hMR_cont : ContinuousOn (fun q => MR M P ((M.m : ℝ) * q)) (Icc 0 (qRhoM M ρ)) := by
    refine (MR_continuousOn M P).comp (continuous_const.mul continuous_id).continuousOn ?_
    intro q hq
    exact ⟨mul_nonneg M.m_pos_real.le hq.1, by
      have := hq.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
  have hMR_anti : AntitoneOn (fun q => MR M P ((M.m : ℝ) * q)) (Icc 0 (qRhoM M ρ)) := by
    intro x hx y hy hxy
    have hx' : (M.m : ℝ) * x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg M.m_pos_real.le hx.1, by
        have := hx.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
    have hy' : (M.m : ℝ) * y ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg M.m_pos_real.le hy.1, by
        have := hy.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
    exact MR_antitoneOn M P (by rw [ha]; exact hpsi_mono) hx' hy'
      (mul_le_mul_of_nonneg_left hxy M.m_pos_real.le)
  have hMR_0 : MR M P ((M.m : ℝ) * 0) = 1 := by
    unfold MR; rw [mul_zero, P.hP_zero, psi_one_eq_one]
  have hMR_qρ : MR M P ((M.m : ℝ) * qRhoM M ρ) = M.psi ρ := by
    unfold MR qRhoM
    rw [ha, max_eq_left hρ0, mul_div_cancel₀ _ M.m_pos_real.ne', P.hP_left ρ (by rw [ha]; exact ⟨hρ0, hρ1.le⟩)]
  have hMR_qρ_lt : MR M P ((M.m : ℝ) * qRhoM M ρ) < ρ := by
    rw [hMR_qρ]; exact psi_lt_self_of_lt_one M (by rw [ha]; exact hρ0) hρ1
  let S : Set ℝ := {q ∈ Icc (0 : ℝ) (qRhoM M ρ) | ρ ≤ MR M P ((M.m : ℝ) * q)}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hqρ_pos.le, by rw [hMR_0]; exact hρ1.le⟩
  have hne : S.Nonempty := ⟨0, h0S⟩
  have hbdd : BddAbove S := ⟨qRhoM M ρ, fun q hq => hq.1.2⟩
  have hS_closed : IsClosed S := by
    have hpre : S = Icc 0 (qRhoM M ρ) ∩ (fun q => MR M P ((M.m : ℝ) * q)) ⁻¹' Ici ρ := by
      ext q; simp [S]
    rw [hpre]
    exact hMR_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hqS : qStarRho M P ρ ∈ S := hS_closed.csSup_mem hne hbdd
  have hq_lt : qStarRho M P ρ < qRhoM M ρ := by
    refine lt_of_le_of_ne hqS.1.2 ?_
    intro heq; have := hqS.2; rw [heq] at this; linarith
  have hq_pos : 0 < qStarRho M P ρ := by
    have h1_gt : ρ < MR M P ((M.m : ℝ) * 0) := by rw [hMR_0]; exact hρ1
    have hcont0 := Metric.continuousWithinAt_iff.mp (hMR_cont 0 (left_mem_Icc.mpr hqρ_pos.le))
      ((1 - ρ) / 2) (half_pos (sub_pos.mpr hρ1))
    obtain ⟨δ, hδ, hball⟩ := hcont0
    let u := min (qRhoM M ρ) (δ / 2)
    have hu_pos : 0 < u := lt_min hqρ_pos (half_pos hδ)
    have hu_mem : u ∈ Icc (0 : ℝ) (qRhoM M ρ) := ⟨hu_pos.le, min_le_left _ _⟩
    have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
    have hval := hball hu_mem hdist
    rw [Real.dist_eq, hMR_0, abs_lt] at hval
    have huS : u ∈ S := ⟨hu_mem, by linarith [hval.1]⟩
    exact lt_of_lt_of_le hu_pos (le_csSup hbdd huS)
  have hMR_eq : MR M P ((M.m : ℝ) * qStarRho M P ρ) = ρ := by
    refine le_antisymm ?_ hqS.2
    by_contra hgt; push Not at hgt
    have hca : ContinuousAt (fun q => MR M P ((M.m : ℝ) * q)) (qStarRho M P ρ) :=
      hMR_cont.continuousAt (Icc_mem_nhds hq_pos hq_lt)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hca
      ((MR M P ((M.m : ℝ) * qStarRho M P ρ) - ρ) / 2) (half_pos (sub_pos.mpr hgt))
    let u := min (qRhoM M ρ) (qStarRho M P ρ + δ / 2)
    have hu_gt : qStarRho M P ρ < u := lt_min hq_lt (by linarith)
    have hu_mem : u ∈ Icc (0 : ℝ) (qRhoM M ρ) := ⟨hq_pos.le.trans hu_gt.le, min_le_left _ _⟩
    have hdist : dist u (qStarRho M P ρ) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
      have : u ≤ qStarRho M P ρ + δ / 2 := min_le_right _ _
      linarith
    have hval := hball hdist
    rw [Real.dist_eq, abs_lt] at hval
    have huS : u ∈ S := ⟨hu_mem, by linarith [hval.1]⟩
    exact not_lt.mpr (le_csSup hbdd huS) hu_gt
  refine ⟨⟨hq_pos, hq_lt⟩, hMR_eq, ?_, ?_⟩
  · intro q hq
    rw [← hMR_eq]
    exact hMR_anti ⟨hq.1, hq.2.trans hq_lt.le⟩ hqS.1 hq.2
  · intro q hq
    by_contra hge; push Not at hge
    have hqS' : q ∈ S := ⟨⟨hq_pos.le.trans hq.1.le, hq.2⟩, hge⟩
    exact not_lt.mpr (le_csSup hbdd hqS') hq.1

lemma qStarRho_zero (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) :
    qStarRho M P 0 = qStarM M := by
  obtain ⟨hq_ioo, _, _, hMR0, hge0, hlt0⟩ := qStarM_spec M P ha hpsi_mono
  obtain ⟨hqr_ioo, hMRr0, hger0, hltr0⟩ := qStarRho_spec M P ha hpsi_mono le_rfl zero_lt_one
  rw [qRhoM_zero_of_a_zero M ha] at hqr_ioo hltr0
  refine le_antisymm ?_ ?_
  · by_contra hlt; push Not at hlt
    have := hlt0 (qStarRho M P 0) ⟨hlt, hqr_ioo.2.le⟩
    linarith
  · by_contra hlt; push Not at hlt
    have := hltr0 (qStarM M) ⟨hlt, hq_ioo.2.le⟩
    linarith

lemma qStarRho_tendsto_qStarM (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1))
    (hunique : ∀ v ∈ Icc (0 : ℝ) 1, M.psi v = 0 → v = vStar M)
    {ρ : ℕ → ℝ} (hρ_mem : ∀ n, ρ n ∈ Ico (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n => qStarRho M P (ρ n)) atTop (𝓝 (qStarM M)) := by
  obtain ⟨hq_ioo, _, _, _, _, _⟩ := qStarM_spec M P ha hpsi_mono
  obtain ⟨hv_ioo, hv0, _, hnn⟩ := vStar_spec M ha hpsi_mono
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := min (ε / 2) (qStarM M / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hq_ioo.1)
  have hq_sub_pos : 0 < qStarM M - δ := by have : δ ≤ qStarM M / 2 := min_le_right _ _; linarith
  have hq_sub_lt : qStarM M - δ < qStarM M := by linarith
  have hmq_sub : (M.m : ℝ) * (qStarM M - δ) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg M.m_pos_real.le hq_sub_pos.le, by
      have := (hq_sub_lt.trans hq_ioo.2).le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
  have hmq_star : (M.m : ℝ) * qStarM M ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg M.m_pos_real.le hq_ioo.1.le, by
      have := hq_ioo.2.le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
  have hP_gt : vStar M < P.P ((M.m : ℝ) * (qStarM M - δ)) := by
    have hP_star : P.P ((M.m : ℝ) * qStarM M) = vStar M := by
      unfold qStarM; rw [mul_div_cancel₀ _ M.m_pos_real.ne', P.hP_left _ (by rw [ha]; exact Ioo_subset_Icc_self hv_ioo)]
    rw [← hP_star]
    exact P.hP_strictAnti hmq_sub hmq_star (mul_lt_mul_of_pos_left hq_sub_lt M.m_pos_real)
  have hMR_pos : 0 < MR M P ((M.m : ℝ) * (qStarM M - δ)) := by
    have hP_mem := P.hP_mem _ hmq_sub
    rw [ha] at hP_mem
    have hge : 0 ≤ M.psi (P.P ((M.m : ℝ) * (qStarM M - δ))) := hnn _ ⟨hP_gt.le, hP_mem.2⟩
    refine lt_of_le_of_ne hge ?_
    intro heq
    exact hP_gt.ne' (hunique _ hP_mem heq.symm)
  have hqρ_lim : Tendsto (fun n => qRhoM M (ρ n)) atTop (𝓝 (1 / (M.m : ℝ))) := by
    have hF_lim : Tendsto (fun n => M.F (ρ n)) atTop (𝓝 0) := by
      have hc : ContinuousWithinAt M.F (Icc 0 1) 0 := by
        rw [← ha]; exact M.F_continuousOn M.a (left_mem_Icc.mpr M.ha1.le)
      have h0 : M.F 0 = 0 := by simpa [ha] using M.hF_a
      rw [← h0]
      exact hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_lim
        (Eventually.of_forall fun n => Ico_subset_Icc_self (hρ_mem n)))
    have h1 : Tendsto (fun n => (1 - M.F (ρ n)) / (M.m : ℝ)) atTop (𝓝 ((1 - 0) / (M.m : ℝ))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hF_lim).div_const (M.m : ℝ)
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    unfold qRhoM; rw [ha, max_eq_left (hρ_mem n).1]
  have hev1 : ∀ᶠ n in atTop, ρ n < MR M P ((M.m : ℝ) * (qStarM M - δ)) :=
    hρ_lim.eventually (Iio_mem_nhds hMR_pos)
  have hev2 : ∀ᶠ n in atTop, qStarM M < qRhoM M (ρ n) :=
    hqρ_lim.eventually (Ioi_mem_nhds hq_ioo.2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hρ_lt_MR, hq_lt_qρ⟩ := hN n hn
  obtain ⟨hqr_ioo, hMR_eq, hge_r, hlt_r⟩ :=
    qStarRho_spec M P ha hpsi_mono (hρ_mem n).1 (hρ_mem n).2
  have hle_qstar : qStarRho M P (ρ n) ≤ qStarM M := by
    by_contra hgt; push Not at hgt
    have hneg := (qStarM_spec M P ha hpsi_mono).2.2.2.2.2 (qStarRho M P (ρ n))
      ⟨hgt, hqr_ioo.2.le.trans (qRhoM_le_inv_m M (hρ_mem n).2.le)⟩
    linarith [(hρ_mem n).1]
  have hge_sub : qStarM M - δ ≤ qStarRho M P (ρ n) := by
    by_contra hlt; push Not at hlt
    have := hlt_r (qStarM M - δ) ⟨hlt, (hq_sub_lt.trans hq_lt_qρ).le⟩
    linarith
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle_qstar)]
  have : δ ≤ ε / 2 := min_le_left _ _
  linarith

end MarketParam

/-! ### Section 2: Arbitrary Anonymous BIC Deviations and Lemma S5.1 (Bottom-Boundary Bound) -/

section BottomBoundary

/-- Reduced-form quantity-path representation of an arbitrary anonymous BIC single-unit
mechanism deviation against `SPA(ρ)^{m-1}` under a sequentially rational continuation
(Proposition 3, Remark 1, and Lemma S5.1 / Appendix D Lemma D.3). -/
structure BICDeviation (M : Market) (ρ : ℝ) where
  q0 : ℝ
  t0 : ℝ
  ell : ℝ
  B : ℝ
  t : ℝ → ℝ
  hq0_mem : q0 ∈ Icc (0 : ℝ) 1
  ht0_mem : t0 ∈ Icc (0 : ℝ) 1
  hell_nn : 0 ≤ ell
  hB_nn : 0 ≤ B
  ht_mono : MonotoneOn t (Icc 0 q0)
  ht_bounds : ∀ q ∈ Icc (0 : ℝ) q0, 0 ≤ t q ∧ t q ≤ t0
  hdom : ∀ q ∈ Icc (0 : ℝ) q0, t q + ((M.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1
  hborder : BorderFeasible M q0 t
  hmass_le : t0 + ((M.m : ℝ) - 1) * q0 ≤ 1
  hmass_zero : ρ = 0 → M.a = 0 → t0 + ((M.m : ℝ) - 1) * q0 = 1
  hrent_bot : M.a = 0 → q0 ≤ qRhoM M ρ →
    (M.n : ℝ) * ρ * (excessSupply M t q0 + cm_convexityGap M.n q0 t0 + B) ≤ ell

/-- The trivial no-deviation (`SPA(ρ)` under `uniformVisit`) as a `BICDeviation M ρ`. -/
noncomputable def bicDeviation_baseline (M : Market) (ρ : ℝ) (hρ1 : ρ ≤ 1) :
    BICDeviation M ρ where
  q0 := qRhoM M ρ
  t0 := qRhoM M ρ
  ell := 0
  B := 0
  t := id
  hq0_mem := ⟨by
    unfold qRhoM
    exact div_nonneg (sub_nonneg.mpr (M.F_mem_Icc ⟨le_max_right _ _, max_le hρ1 M.ha1.le⟩).2)
      M.m_pos_real.le, qRhoM_le_one M hρ1⟩
  ht0_mem := ⟨by
    unfold qRhoM
    exact div_nonneg (sub_nonneg.mpr (M.F_mem_Icc ⟨le_max_right _ _, max_le hρ1 M.ha1.le⟩).2)
      M.m_pos_real.le, qRhoM_le_one M hρ1⟩
  hell_nn := le_rfl
  hB_nn := le_rfl
  ht_mono := fun _ _ _ _ h => h
  ht_bounds := fun _ hq => ⟨hq.1, hq.2⟩
  hdom := fun q hq => by
    have hq_le : q ≤ 1 / (M.m : ℝ) := hq.2.trans (qRhoM_le_inv_m M hρ1)
    have hmq : (M.m : ℝ) * q ≤ 1 := by rwa [le_div_iff₀ M.m_pos_real, mul_comm] at hq_le
    refine ⟨?_, ?_⟩
    · change 0 ≤ q + ((M.m : ℝ) - 1) * q; nlinarith [hq.1, M.m_sub_one_pos_real]
    · change q + ((M.m : ℝ) - 1) * q ≤ 1; linarith
  hborder := fun q _ => by simp
  hmass_le := by
    have hq_le := qRhoM_le_inv_m M hρ1
    have hmq : (M.m : ℝ) * qRhoM M ρ ≤ 1 := by rwa [le_div_iff₀ M.m_pos_real, mul_comm] at hq_le
    linarith
  hmass_zero := fun hρ ha => by
    rw [hρ, qRhoM_zero_of_a_zero M ha]
    have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
    field_simp [hm]; ring
  hrent_bot := fun _ _ => by
    unfold excessSupply cm_convexityGap; simp

/-- **Embedding of Every Hierarchical Deviation & SR Continuation into `BICDeviation M ρ`**:
Every unilateral hierarchical deviation `mech : HierarchicalMech` and every sequentially rational
continuation `θ` against `SPA(ρ)^{m-1}` induces a `D : BICDeviation M ρ` with `D.B = 0` and
`pathRev M P.P ρ D.q0 D.t0 D.ell D.t = sellerRev M mech θ 0`. -/
noncomputable def bicDeviation_of_isSR (M : Market) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mech : HierarchicalMech) (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ) :
    BICDeviation M ρ := by
  let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 mech θ hSR
  have hmass_exact : C.t0 + ((M.m : ℝ) - 1) * C.q0 = 1 - M.F C.v_bar := by
    have hm := C.mass_conservation C.v_hat_mem_Icc_a C.hρ_le_vhat
    have hT_diff : C.t0 - C.T C.v_hat = M.F C.v_hat - M.F C.v_bar := by
      have hw_ivl := (intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le).mpr C.w1_integrableOn
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le C.v_bar_mem_Icc.1 C.v_bar_mem_Icc.2)
          (mem_uIcc_of_le C.v_hat_mem_Icc_a.1 C.v_hat_mem_Icc_a.2)))
        (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le C.v_hat_mem_Icc_a.1 C.v_hat_mem_Icc_a.2)
          right_mem_uIcc))
      have hTd : C.t0 - C.T C.v_hat = ∫ v in C.v_bar..C.v_hat, C.w1 v := by
        unfold UnilateralContinuation.t0 UnilateralContinuation.T UnilateralContinuation.F1 effDist
        dsimp only [UnilateralContinuation.w1] at hsplit ⊢; linarith
      rw [hTd, intervalIntegral.integral_of_le C.v_bar_le_v_hat, ← integral_Icc_eq_integral_Ioc]
      have hae : (fun v => C.w1 v) =ᵐ[volume.restrict (Icc C.v_bar C.v_hat)] M.f := by
        filter_upwards [C.hθ_below_vhat] with v hv
        unfold UnilateralContinuation.w1; rw [hv, one_mul]
      rw [integral_congr_ae hae, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le C.v_bar_le_v_hat,
          M.integral_f C.v_bar_mem_Icc.2 C.hv_hat_mem.2]
    change C.T C.v_hat + ((M.m : ℝ) - 1) * C.q0 = 1 - M.F C.v_hat at hm
    linarith
  -- Bottom-boundary rent inequality `n * ρ * (E(q0) + η) ≤ C.ell` (Lemma D.3)
  have hrent_gen : (M.n : ℝ) * ρ * (excessSupply M C.t C.q0 + cm_convexityGap M.n C.q0 C.t0) ≤ C.ell := by
    rw [show cm_convexityGap M.n C.q0 C.t0 = convexityGap M.n C.q0 C.t0 from rfl,
        C.lemmaB1_excess_add_eta_eq.1]
    have hT_diff : C.t0 - C.T C.v_hat = ∫ v in C.v_bar..C.v_hat, C.w1 v := by
      have hw_ivl := (intervalIntegrable_iff_integrableOn_Icc_of_le M.ha1.le).mpr C.w1_integrableOn
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le C.v_bar_mem_Icc.1 C.v_bar_mem_Icc.2)
          (mem_uIcc_of_le C.v_hat_mem_Icc_a.1 C.v_hat_mem_Icc_a.2)))
        (hw_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le C.v_hat_mem_Icc_a.1 C.v_hat_mem_Icc_a.2)
          right_mem_uIcc))
      unfold UnilateralContinuation.t0 UnilateralContinuation.T UnilateralContinuation.F1 effDist
      dsimp only [UnilateralContinuation.w1] at hsplit ⊢; linarith
    have hw_int : IntervalIntegrable C.w1 volume C.v_bar C.v_hat :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le C.v_bar_le_v_hat).mpr
        (C.w1_integrableOn.mono_set (Icc_subset_Icc C.v_bar_mem_Icc.1 C.hv_hat_mem.2))
    have hF1_mono : MonotoneOn C.F1 (Iic 1) := effDist_monotoneOn M C.θ C.j0
    have hF1_mem : ∀ u ≤ 1, C.F1 u ∈ Icc (0 : ℝ) 1 := fun u hu => effDist_mem_Icc M C.θ C.j0 hu
    have hx_mono : MonotoneOn (alloc M mech C.F1) (Iic 1) := alloc_monotoneOn M mech hF1_mono hF1_mem
    have hx_ivl : IntervalIntegrable (alloc M mech C.F1) volume 0 1 :=
      (hx_mono.mono (by rw [uIcc_of_le zero_le_one]; exact fun u hu => hu.2)).intervalIntegrable
    have hxw_int : IntervalIntegrable (fun v => alloc M mech C.F1 v * C.w1 v) volume C.v_bar C.v_hat := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le C.v_bar_le_v_hat]
      have hw_on : IntegrableOn C.w1 (Icc C.v_bar C.v_hat) :=
        C.w1_integrableOn.mono_set (Icc_subset_Icc C.v_bar_mem_Icc.1 C.hv_hat_mem.2)
      have hxm : AEStronglyMeasurable (alloc M mech C.F1) (volume.restrict (Icc C.v_bar C.v_hat)) :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le C.v_bar_le_v_hat).mp
          (hx_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (M.ha0.trans C.v_bar_mem_Icc.1) C.v_bar_mem_Icc.2)
            (mem_uIcc_of_le (M.ha0.trans C.v_hat_mem_Icc_a.1) C.hv_hat_mem.2)))).aestronglyMeasurable
      refine hw_on.mono' (hxm.mul hw_on.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hxv := alloc_mem_Icc M mech hF1_mono hF1_mem (hv.2.trans C.hv_hat_mem.2)
      have hwu := C.w1_nonneg ⟨C.v_bar_mem_Icc.1.trans hv.1, hv.2.trans C.hv_hat_mem.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hxv.1 hwu)]; nlinarith [hxv.2]
    have hpay_int : IntervalIntegrable (fun v => payment M mech C.F1 v * C.w1 v) volume C.v_bar C.v_hat := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le C.v_bar_le_v_hat]
      have hw_on : IntegrableOn C.w1 (Icc C.v_bar C.v_hat) :=
        C.w1_integrableOn.mono_set (Icc_subset_Icc C.v_bar_mem_Icc.1 C.hv_hat_mem.2)
      have hxm : AEStronglyMeasurable (alloc M mech C.F1) (volume.restrict (Icc C.v_bar C.v_hat)) :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le C.v_bar_le_v_hat).mp
          (hx_ivl.mono_set (uIcc_subset_uIcc (mem_uIcc_of_le (M.ha0.trans C.v_bar_mem_Icc.1) C.v_bar_mem_Icc.2)
            (mem_uIcc_of_le (M.ha0.trans C.v_hat_mem_Icc_a.1) C.hv_hat_mem.2)))).aestronglyMeasurable
      have hs_cont : ContinuousOn (surplus M mech C.F1) (Icc C.v_bar C.v_hat) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval
          ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hx_ivl |> fun h => by rwa [uIcc_of_le zero_le_one])
        rw [uIcc_of_le zero_le_one] at h1
        exact h1.mono (Icc_subset_Icc (M.ha0.trans C.v_bar_mem_Icc.1) C.hv_hat_mem.2)
      have hpm : AEStronglyMeasurable (payment M mech C.F1) (volume.restrict (Icc C.v_bar C.v_hat)) :=
        ((continuousOn_id.aestronglyMeasurable measurableSet_Icc).mul hxm).sub
          (hs_cont.aestronglyMeasurable measurableSet_Icc)
      refine (hw_on.const_mul 2).mono' (hpm.mul hw_on.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans (C.v_bar_mem_Icc.1.trans hv.1), hv.2.trans C.hv_hat_mem.2⟩
      have hxv := alloc_mem_Icc M mech hF1_mono hF1_mem hv01.2
      have hsv_nn : 0 ≤ surplus M mech C.F1 v :=
        intervalIntegral.integral_nonneg hv01.1 (fun u hu => (alloc_mem_Icc M mech hF1_mono hF1_mem (hu.2.trans hv01.2)).1)
      have hsv_le : surplus M mech C.F1 v ≤ 1 := by
        calc ∫ u in (0 : ℝ)..v, alloc M mech C.F1 u
            ≤ ∫ _ in (0 : ℝ)..v, (1 : ℝ) :=
              intervalIntegral.integral_mono_on hv01.1
                (hx_ivl.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc_of_le hv01.1 hv01.2)))
                intervalIntegrable_const (fun u hu => (alloc_mem_Icc M mech hF1_mono hF1_mem (hu.2.trans hv01.2)).2)
          _ = v := by simp
          _ ≤ 1 := hv01.2
      have hpay_abs : |payment M mech C.F1 v| ≤ 2 := by
        unfold payment; rw [abs_le]; constructor <;> nlinarith [hv01.1, hv01.2, hxv.1, hxv.2]
      have hwu := C.w1_nonneg ⟨C.v_bar_mem_Icc.1.trans hv.1, hv.2.trans C.hv_hat_mem.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hwu]; nlinarith
    have hsplit_lhs : ∫ v in C.v_bar..C.v_hat, ((1 - C.q0) ^ (M.n - 1) - alloc M mech C.F1 v) * C.w1 v =
        (1 - C.q0) ^ (M.n - 1) * (C.t0 - C.T C.v_hat) - ∫ v in C.v_bar..C.v_hat, alloc M mech C.F1 v * C.w1 v := by
      have heq : (fun v => ((1 - C.q0) ^ (M.n - 1) - alloc M mech C.F1 v) * C.w1 v) =
          fun v => (1 - C.q0) ^ (M.n - 1) * C.w1 v - alloc M mech C.F1 v * C.w1 v := by ext v; ring
      rw [heq, intervalIntegral.integral_sub (hw_int.const_mul _) hxw_int,
          intervalIntegral.integral_const_mul, ← hT_diff]
    have hpay_le : ∫ v in C.v_bar..C.v_hat, payment M mech C.F1 v * C.w1 v ≤
        ρ * ∫ v in C.v_bar..C.v_hat, alloc M mech C.F1 v * C.w1 v := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le C.v_bar_le_v_hat,
          intervalIntegral.integral_of_le C.v_bar_le_v_hat, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le C.v_bar_le_v_hat).mp hpay_int)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le C.v_bar_le_v_hat).mp (hxw_int.const_mul ρ))
        measurableSet_Ioo fun v hv => ?_
      have hwu := C.w1_nonneg ⟨C.v_bar_mem_Icc.1.trans hv.1.le, hv.2.le.trans C.hv_hat_mem.2⟩
      have hxv := alloc_mem_Icc M mech hF1_mono hF1_mem (hv.2.le.trans C.hv_hat_mem.2)
      have hpt : payment M mech C.F1 v ≤ ρ * alloc M mech C.F1 v := by
        rcases lt_or_ge v ρ with hv_lt | hv_ge
        · have hv0 : 0 ≤ v := M.ha0.trans (C.v_bar_mem_Icc.1.trans hv.1.le)
          have hs_nn : 0 ≤ surplus M mech C.F1 v :=
            intervalIntegral.integral_nonneg hv0 (fun u hu => (alloc_mem_Icc M mech hF1_mono hF1_mem (hu.2.trans (hv.2.le.trans C.hv_hat_mem.2))).1)
          unfold payment; nlinarith [hxv.1]
        · have hid := C.rent_excess_identity ⟨max_le hv_ge hv.1.le, hv.2.le⟩
          have hσ_nn : 0 ≤ surplus M mech C.F1 C.v_hat - surplus M (SPA ρ hρ0 hρ1.le) C.F_riv C.v_hat :=
            sub_nonneg.mpr (C.hs_below (hv.1.trans hv.2) C.v_hat (right_mem_Icc.mpr C.hv_hat_mem.1))
          have hδ_nn : 0 ≤ (1 - C.q0) ^ (M.n - 1) - alloc M mech C.F1 v :=
            sub_nonneg.mpr (C.alloc_le_c0_below_vhat ⟨hv.1.le, hv.2⟩)
          have hint_nn : 0 ≤ ∫ u in v..C.v_hat, ((1 - C.q0) ^ (M.n - 1) - alloc M mech C.F1 u) := by
            rw [intervalIntegral.integral_of_le hv.2.le, integral_Ioc_eq_integral_Ioo]
            refine setIntegral_nonneg measurableSet_Ioo fun u hu =>
              sub_nonneg.mpr (C.alloc_le_c0_below_vhat ⟨hv.1.le.trans hu.1.le, hu.2⟩)
          nlinarith
      calc payment M mech C.F1 v * C.w1 v ≤ (ρ * alloc M mech C.F1 v) * C.w1 v :=
            mul_le_mul_of_nonneg_right hpt hwu
        _ = ρ * (alloc M mech C.F1 v * C.w1 v) := by ring
    unfold UnilateralContinuation.ell
    rw [hsplit_lhs]
    have := mul_le_mul_of_nonneg_left hpay_le M.n_pos_real.le
    linarith
  exact
    { q0 := C.q0
      t0 := C.t0
      ell := C.ell
      B := 0
      t := C.t
      hq0_mem := C.q0_mem_Icc
      ht0_mem := C.t0_mem_Icc
      hell_nn := C.ell_nonneg
      hB_nn := le_rfl
      ht_mono := C.t_monotoneOn
      ht_bounds := fun q hq => C.t_mem_Icc hq
      hdom := fun q hq => by
        have hspec := C.vOfQ_spec hq
        have hv_a : C.vOfQ q ∈ Icc M.a 1 := ⟨C.v_hat_mem_Icc_a.1.trans hspec.1.1, hspec.1.2⟩
        have hm := C.mass_conservation hv_a (C.hρ_le_vhat.trans hspec.1.1)
        rw [hspec.2] at hm
        change C.T (C.vOfQ q) + ((M.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1
        rw [hm]
        have hF := M.F_mem_Icc hv_a
        exact ⟨by linarith [hF.2], by linarith [hF.1]⟩
      hborder := C.prop3_border_q
      hmass_le := by
        rw [hmass_exact]
        linarith [(M.F_mem_Icc C.v_bar_mem_Icc).1]
      hmass_zero := fun hρ ha => by
        rw [hmass_exact]
        have hvbar0 : C.v_bar = M.a := by
          unfold UnilateralContinuation.v_bar
          rw [hρ, ha, min_eq_right mech.hr0, max_self]
        rw [hvbar0, M.hF_a, sub_zero]
      hrent_bot := fun _ _ => by simpa only [add_zero] using hrent_gen }

lemma bicDeviation_of_isSR_rev (M : Market) (P : M.InverseDemand)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (mech : HierarchicalMech) (θ : VisitStrategy M)
    (hSR : IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ) :
    let D := bicDeviation_of_isSR M ρ hρ0 hρ1 mech θ hSR
    pathRev M P.P ρ D.q0 D.t0 D.ell D.t = sellerRev M mech θ 0 := by
  intro D
  have h := (unilateralContinuation_of_isSR M ρ hρ0 hρ1 mech θ hSR).prop3_quantity_path_rev P
  exact h.symm

/-- **Lemma S5.1 / Appendix D Lemma D.3 (`lem_bottom_boundary_bound`)**:
Whenever `a = 0`, `ρ ∈ [0, 1)`, and an arbitrary anonymous BIC deviation `D : BICDeviation M ρ`
satisfies `D.q0 ≤ qRhoM M ρ`,
`R₁ - R*(ρ) ≤ ρ * ((1 - q_ρ)^n - (1 - t0)^n) - n * ρ * (E(q0) + B)
              + ∫_0^{q0} [Π(t(q), q) - Π(q, q)] W(q) dq
              - ∫_{q0}^{q_ρ} q * (P(m q) - ρ) * W(q) dq`. -/
theorem lem_bottom_boundary_bound (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    {ρ : ℝ} (_hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (D : BICDeviation M ρ) (hq0_le : D.q0 ≤ qRhoM M ρ) :
    pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
      pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id ≤
      ρ * ((1 - qRhoM M ρ) ^ M.n - (1 - D.t0) ^ M.n) -
      (M.n : ℝ) * ρ * (excessSupply M D.t D.q0 + D.B) +
      (∫ q in (0 : ℝ)..D.q0, (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q) -
      (∫ q in D.q0..(qRhoM M ρ), q * (P.P ((M.m : ℝ) * q) - ρ) * M.W q) := by
  set q_ρ := qRhoM M ρ
  have hq0_nn : 0 ≤ D.q0 := D.hq0_mem.1
  have hqρ_pos : 0 < q_ρ := qRhoM_pos M hρ1
  have hqρ_le : q_ρ ≤ 1 / (M.m : ℝ) := qRhoM_le_inv_m M hρ1.le
  have hrent := D.hrent_bot ha hq0_le
  -- Integrability of Cournot integrands
  have hid_dom : ∀ q ∈ Icc (0 : ℝ) q_ρ, q + ((M.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
    intro q hq
    have harg : q + ((M.m : ℝ) - 1) * q = (M.m : ℝ) * q := by ring
    rw [harg]
    have hmq : (M.m : ℝ) * q ≤ 1 := by
      have := hq.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this
    exact ⟨mul_nonneg M.m_pos_real.le hq.1, hmq⟩
  have hint_t : IntervalIntegrable (fun q => M.cournotRev P.P (D.t q) q * M.W q) volume 0 D.q0 :=
    monotoneOn_cournot_integrable M hq0_nn P D.ht_mono D.hdom
  have hint_id_full : IntervalIntegrable (fun q => M.cournotRev P.P q q * M.W q) volume 0 q_ρ :=
    monotoneOn_cournot_integrable M hqρ_pos.le P (fun _ _ _ _ h => h) hid_dom
  have hint_id_0 : IntervalIntegrable (fun q => M.cournotRev P.P q q * M.W q) volume 0 D.q0 :=
    hint_id_full.mono_set (by rw [uIcc_of_le hq0_nn, uIcc_of_le hqρ_pos.le]; exact Icc_subset_Icc_right hq0_le)
  have hint_id_tail : IntervalIntegrable (fun q => M.cournotRev P.P q q * M.W q) volume D.q0 q_ρ :=
    hint_id_full.mono_set (by rw [uIcc_of_le hq0_le, uIcc_of_le hqρ_pos.le]; exact Icc_subset_Icc_left hq0_nn)
  have hsplit_id := intervalIntegral.integral_add_adjacent_intervals hint_id_0 hint_id_tail
  have hsub_0 : (∫ q in (0 : ℝ)..D.q0, M.cournotRev P.P (D.t q) q * M.W q) -
      (∫ q in (0 : ℝ)..D.q0, M.cournotRev P.P q q * M.W q) =
      ∫ q in (0 : ℝ)..D.q0, (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q := by
    rw [← intervalIntegral.integral_sub hint_t hint_id_0]
    apply intervalIntegral.integral_congr; intro q _; ring
  -- Identity for `∫_{q0}^{q_ρ} q * ρ * W(q) dq`
  have hint_qρW : IntervalIntegrable (fun q => q * ρ * M.W q) volume D.q0 q_ρ :=
    ((continuous_id.mul continuous_const).mul (cm_W_continuous M)).intervalIntegrable _ _
  have hqW_eval : ∫ q in D.q0..q_ρ, q * ρ * M.W q =
      (M.n : ℝ) * ρ * (D.q0 * (1 - D.q0) ^ (M.n - 1) - q_ρ * (1 - q_ρ) ^ (M.n - 1) +
        h_n M.n q_ρ - h_n M.n D.q0) := by
    have hu1 := integral_u_mul_one_sub_pow M.hn D.q0
    have hu2 := integral_u_mul_one_sub_pow M.hn q_ρ
    have hint_u : ∀ a b : ℝ, IntervalIntegrable (fun u => u * (1 - u) ^ (M.n - 2)) volume a b :=
      fun a b => (continuous_id.mul ((continuous_const.sub continuous_id).pow _)).intervalIntegrable a b
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hint_u 0 D.q0) (hint_u D.q0 q_ρ)
    have hrew : ∫ q in D.q0..q_ρ, q * ρ * M.W q =
        (M.n : ℝ) * ρ * (((M.n : ℝ) - 1) * ∫ u in D.q0..q_ρ, u * (1 - u) ^ (M.n - 2)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro q _; unfold Market.W; ring
    have hsp_mul : ((M.n : ℝ) - 1) * (∫ x in (0 : ℝ)..D.q0, x * (1 - x) ^ (M.n - 2)) +
        ((M.n : ℝ) - 1) * (∫ x in D.q0..q_ρ, x * (1 - x) ^ (M.n - 2)) =
        ((M.n : ℝ) - 1) * (∫ x in (0 : ℝ)..q_ρ, x * (1 - x) ^ (M.n - 2)) := by
      rw [← mul_add, hsp]
    have hdiff_u : ((M.n : ℝ) - 1) * ∫ u in D.q0..q_ρ, u * (1 - u) ^ (M.n - 2) =
        D.q0 * (1 - D.q0) ^ (M.n - 1) - q_ρ * (1 - q_ρ) ^ (M.n - 1) +
          h_n M.n q_ρ - h_n M.n D.q0 := by linarith [hu1, hu2, hsp_mul]
    rw [hrew, hdiff_u]
  have htail_eq : ∫ q in D.q0..q_ρ, q * (P.P ((M.m : ℝ) * q) - ρ) * M.W q =
      (∫ q in D.q0..q_ρ, M.cournotRev P.P q q * M.W q) - ∫ q in D.q0..q_ρ, q * ρ * M.W q := by
    rw [← intervalIntegral.integral_sub hint_id_tail hint_qρW]
    apply intervalIntegral.integral_congr; intro q _; dsimp only
    unfold Market.cournotRev
    have hmq : q + ((M.m : ℝ) - 1) * q = (M.m : ℝ) * q := by ring
    rw [hmq]; ring
  have hη_unfold : (M.n : ℝ) * ρ * cm_convexityGap M.n D.q0 D.t0 =
      ρ * ((1 - D.t0) ^ M.n - (1 - D.q0) ^ M.n) +
      (M.n : ℝ) * ρ * (1 - D.q0) ^ (M.n - 1) * (D.t0 - D.q0) := by
    unfold cm_convexityGap probScale
    have hn_ne : (M.n : ℝ) ≠ 0 := M.n_pos_real.ne'
    field_simp [hn_ne]; ring
  have hhn_diff : (M.n : ℝ) * ρ * (h_n M.n q_ρ - h_n M.n D.q0) =
      ρ * ((1 - D.q0) ^ M.n - (1 - q_ρ) ^ M.n) := by
    unfold h_n
    have hn_ne : (M.n : ℝ) ≠ 0 := M.n_pos_real.ne'
    field_simp [hn_ne]; ring
  unfold pathRev
  simp only [id_eq, sub_zero]
  linarith [hrent, hsplit_id, hsub_0, hqW_eval, htail_eq, hη_unfold, hhn_diff]

end BottomBoundary

/-! ### Section 3: Theorem S5.2 / Theorem 7(i) — Fixed-`m`, Large-`n` Exponential Rate -/

section FixedMLargeN

/-- Worst-case unilateral hierarchical deviation gain over symmetric `SPA(ρ)^m`. -/
noncomputable def epsHier (M : Market) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : ℝ :=
  sSup {g : ℝ | ∃ (mech : HierarchicalMech) (θ : VisitStrategy M),
    IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ ∧
    g = sellerRev M mech θ 0 - sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0}

/-- Worst-case unilateral anonymous BIC deviation gain over symmetric `SPA(ρ)^m`. -/
noncomputable def epsBIC (M : Market) (P : M.InverseDemand) (ρ : ℝ) : ℝ :=
  sSup {g : ℝ | ∃ D : BICDeviation M ρ,
    g = pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
        pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id}

lemma integral_W_eq (M : Market) {a b : ℝ} :
    ∫ q in a..b, M.W q = (M.n : ℝ) * ((1 - a) ^ (M.n - 1) - (1 - b) ^ (M.n - 1)) := by
  let H : ℝ → ℝ := fun q => -(M.n : ℝ) * (1 - q) ^ (M.n - 1)
  have hd : ∀ q ∈ uIcc a b, HasDerivAt H (M.W q) q := fun q _ => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := (hasDerivAt_id q).const_sub (1 : ℝ)
    have h2 : HasDerivAt H (-(M.n : ℝ) * (((M.n - 1 : ℕ) : ℝ) * (1 - q) ^ (M.n - 1 - 1) * (-1))) q :=
      (h1.pow (M.n - 1)).const_mul (-(M.n : ℝ))
    have hn_cast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
    have hn_sub : M.n - 1 - 1 = M.n - 2 := by omega
    have hdeq : -(M.n : ℝ) * (((M.n - 1 : ℕ) : ℝ) * (1 - q) ^ (M.n - 1 - 1) * (-1)) = M.W q := by
      unfold Market.W; rw [hn_cast, hn_sub]; ring
    rwa [hdeq] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((cm_W_continuous M).intervalIntegrable a b)]
  dsimp [H]; ring

lemma integral_q_sub_mul_W (M : Market) (q₀ b : ℝ) :
    ∫ q in q₀..b, (q - q₀) * M.W q =
      (1 - q₀) ^ M.n - (1 - b) ^ M.n - (M.n : ℝ) * (b - q₀) * (1 - b) ^ (M.n - 1) := by
  let H : ℝ → ℝ := fun q => -(M.n : ℝ) * (q - q₀) * (1 - q) ^ (M.n - 1) - (1 - q) ^ M.n
  have hd : ∀ q ∈ uIcc q₀ b, HasDerivAt H ((q - q₀) * M.W q) q := fun q _ => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := (hasDerivAt_id q).const_sub (1 : ℝ)
    have hp1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (M.n - 1))
        (((M.n - 1 : ℕ) : ℝ) * (1 - q) ^ (M.n - 1 - 1) * (-1)) q := h1.pow (M.n - 1)
    have hp2 : HasDerivAt (fun x : ℝ => (1 - x) ^ M.n)
        ((M.n : ℝ) * (1 - q) ^ (M.n - 1) * (-1)) q := h1.pow M.n
    have hl : HasDerivAt (fun x : ℝ => -(M.n : ℝ) * (x - q₀)) (-(M.n : ℝ)) q := by
      simpa using ((hasDerivAt_id q).sub_const q₀).const_mul (-(M.n : ℝ))
    have htot : HasDerivAt H
        ((-(M.n : ℝ)) * (1 - q) ^ (M.n - 1) +
          (-(M.n : ℝ) * (q - q₀)) * (((M.n - 1 : ℕ) : ℝ) * (1 - q) ^ (M.n - 1 - 1) * (-1)) -
          (M.n : ℝ) * (1 - q) ^ (M.n - 1) * (-1)) q :=
      (hl.mul hp1).sub hp2
    have hn_cast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := M.hn; omega), Nat.cast_one]
    have hn_sub : M.n - 1 - 1 = M.n - 2 := by omega
    have hdeq :
        (-(M.n : ℝ)) * (1 - q) ^ (M.n - 1) +
          (-(M.n : ℝ) * (q - q₀)) * (((M.n - 1 : ℕ) : ℝ) * (1 - q) ^ (M.n - 1 - 1) * (-1)) -
          (M.n : ℝ) * (1 - q) ^ (M.n - 1) * (-1) = (q - q₀) * M.W q := by
      unfold Market.W; rw [hn_cast, hn_sub]; ring
    rwa [hdeq] at htot
  have hint : IntervalIntegrable (fun q => (q - q₀) * M.W q) volume q₀ b :=
    ((continuous_id.sub continuous_const).mul (cm_W_continuous M)).intervalIntegrable q₀ b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp [H]; ring

lemma epsBIC_bddAbove (M : Market) (P : M.InverseDemand) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1) :
    BddAbove {g : ℝ | ∃ D : BICDeviation M ρ,
      g = pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
          pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id} := by
  refine ⟨(M.n : ℝ) * ρ + (M.n : ℝ) - pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id, ?_⟩
  rintro g ⟨D, rfl⟩
  have h1 : (M.n : ℝ) * ρ * D.t0 * (1 - D.q0) ^ (M.n - 1) ≤ (M.n : ℝ) * ρ := by
    have hpow : (1 - D.q0) ^ (M.n - 1) ≤ 1 := pow_le_one₀ (by linarith [D.hq0_mem.2]) (by linarith [D.hq0_mem.1])
    have ht0 : D.t0 * (1 - D.q0) ^ (M.n - 1) ≤ 1 := by
      calc D.t0 * (1 - D.q0) ^ (M.n - 1) ≤ 1 * 1 :=
            mul_le_mul D.ht0_mem.2 hpow (pow_nonneg (by linarith [D.hq0_mem.2]) _) zero_le_one
        _ = 1 := one_mul 1
    calc (M.n : ℝ) * ρ * D.t0 * (1 - D.q0) ^ (M.n - 1)
        = (M.n : ℝ) * ρ * (D.t0 * (1 - D.q0) ^ (M.n - 1)) := by ring
      _ ≤ (M.n : ℝ) * ρ * 1 := mul_le_mul_of_nonneg_left ht0 (mul_nonneg M.n_pos_real.le hρ0)
      _ = (M.n : ℝ) * ρ := mul_one _
  have hint_t := monotoneOn_cournot_integrable M D.hq0_mem.1 P D.ht_mono D.hdom
  have h2 : ∫ q in (0 : ℝ)..D.q0, M.cournotRev P.P (D.t q) q * M.W q ≤ (M.n : ℝ) := by
    calc ∫ q in (0 : ℝ)..D.q0, M.cournotRev P.P (D.t q) q * M.W q
        ≤ ∫ q in (0 : ℝ)..D.q0, M.W q := by
          apply intervalIntegral.integral_mono_on D.hq0_mem.1 hint_t
            ((cm_W_continuous M).intervalIntegrable _ _)
          intro q hq
          have hP := P.hP_mem _ (D.hdom q hq)
          have hPi : M.cournotRev P.P (D.t q) q ≤ 1 := by
            unfold Market.cournotRev
            calc D.t q * P.P (D.t q + ((M.m : ℝ) - 1) * q) ≤ 1 * 1 :=
                  mul_le_mul ((D.ht_bounds q hq).2.trans D.ht0_mem.2) hP.2
                    (M.ha0.trans hP.1) zero_le_one
              _ = 1 := one_mul 1
          have hW := cm_W_nonneg M (hq.2.trans D.hq0_mem.2)
          nlinarith
      _ = (M.n : ℝ) * (1 - (1 - D.q0) ^ (M.n - 1)) := by
          rw [integral_W_eq, sub_zero, one_pow]
      _ ≤ (M.n : ℝ) := by
          have : 0 ≤ (1 - D.q0) ^ (M.n - 1) := pow_nonneg (by linarith [D.hq0_mem.2]) _
          nlinarith [M.n_pos_real]
  unfold pathRev
  linarith [D.hell_nn]

lemma epsHier_le_epsBIC (M : Market) (P : M.InverseDemand)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ epsHier M ρ hρ0 hρ1 ∧ epsHier M ρ hρ0 hρ1 ≤ epsBIC M P ρ := by
  have hbdd := epsBIC_bddAbove M P hρ0 hρ1
  have h0_hier : (0 : ℝ) ∈ {g : ℝ | ∃ (mech : HierarchicalMech) (θ : VisitStrategy M),
      IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ ∧
      g = sellerRev M mech θ 0 - sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0} := by
    refine ⟨SPA ρ hρ0 hρ1.le, uniformVisit M, ?_, by ring⟩
    have hprof : unilateralProfile M (SPA ρ hρ0 hρ1.le) ρ hρ0 hρ1.le =
        fun _ => SPA ρ hρ0 hρ1.le := by ext j; simp [unilateralProfile]
    rw [hprof]; exact (prop1_symmetric M ρ hρ0 hρ1.le).1
  have hsub : {g : ℝ | ∃ (mech : HierarchicalMech) (θ : VisitStrategy M),
      IsSR M (unilateralProfile M mech ρ hρ0 hρ1.le) θ ∧
      g = sellerRev M mech θ 0 - sellerRev M (SPA ρ hρ0 hρ1.le) (uniformVisit M) 0} ⊆
      {g : ℝ | ∃ D : BICDeviation M ρ,
        g = pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
            pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id} := by
    rintro g ⟨mech, θ, hSR, rfl⟩
    refine ⟨bicDeviation_of_isSR M ρ hρ0 hρ1 mech θ hSR, ?_⟩
    rw [bicDeviation_of_isSR_rev M P ρ hρ0 hρ1 mech θ hSR,
        int_sellerRev_symmetric_SPA M P ρ hρ0 hρ1]
    rfl
  exact ⟨le_csSup (hbdd.mono hsub) h0_hier, csSup_le_csSup hbdd ⟨0, h0_hier⟩ hsub⟩

/-- **Universal BIC Upper Bound for Arbitrary `ρ ∈ [0, 1)`** (Theorem 7(i)):
For `a = 0`, nondecreasing `ψ_m`, and ANY `ρ ∈ [0, 1)`, EVERY `D : BICDeviation M ρ` satisfies
`R₁(D) - R*(ρ) ≤ n * (1 + ρ) * (1 - q_*(ρ))^(n - 1)`, and hence
`epsBIC M P ρ ≤ n * (1 + ρ) * (1 - qStarRho M P ρ)^(n - 1)`. -/
theorem thm_eps_rho_bic_upper (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ D : BICDeviation M ρ,
      pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
        pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id ≤
        (M.n : ℝ) * (1 + ρ) * (1 - qStarRho M P ρ) ^ (M.n - 1)) ∧
    epsBIC M P ρ ≤ (M.n : ℝ) * (1 + ρ) * (1 - qStarRho M P ρ) ^ (M.n - 1) := by
  set q_ρ := qRhoM M ρ
  set q_s := qStarRho M P ρ
  obtain ⟨hqs_ioo, hMR_qs, hMR_ge, _⟩ := qStarRho_spec M P ha hpsi_mono hρ0 hρ1
  have hqρ_le : q_ρ ≤ 1 / (M.m : ℝ) := qRhoM_le_inv_m M hρ1.le
  have hqs_le_invm : q_s ≤ 1 / (M.m : ℝ) := hqs_ioo.2.le.trans hqρ_le
  have hqs_le1 : q_s ≤ 1 := hqs_le_invm.trans (inv_m_le_one M)
  have hmain : ∀ D : BICDeviation M ρ,
      pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
        pathRev M P.P ρ q_ρ q_ρ 0 id ≤
        (M.n : ℝ) * (1 + ρ) * (1 - q_s) ^ (M.n - 1) := by
    intro D
    -- Reusable Abel-IBP tangent bound on `[0, q_cap]` whenever `q_cap ≤ min D.q0 q_s`
    have htan_prefix : ∀ q_cap : ℝ, 0 ≤ q_cap → q_cap ≤ D.q0 → q_cap ≤ q_s →
        ∫ q in (0 : ℝ)..q_cap, (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q ≤
          (M.n : ℝ) * MR M P ((M.m : ℝ) * q_cap) * excessSupply M D.t q_cap := by
      intro q_cap hqc0 hqcD hqcs
      have hqc_invm : q_cap ≤ 1 / (M.m : ℝ) := hqcs.trans hqs_le_invm
      have hqc1 : q_cap ≤ 1 := hqc_invm.trans (inv_m_le_one M)
      let ϱ : ℝ → ℝ := fun q => MR M P ((M.m : ℝ) * q)
      let h : ℝ → ℝ := fun q => ((M.n : ℝ) - 1) * (D.t q - q) * (1 - q) ^ (M.n - 2)
      have hϱ_cont : ContinuousOn ϱ (Icc 0 q_cap) := by
        refine (MR_continuousOn M P).comp (continuous_const.mul continuous_id).continuousOn ?_
        intro q hq
        exact ⟨mul_nonneg M.m_pos_real.le hq.1, by
          have := hq.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
      have hϱ_anti : AntitoneOn ϱ (Icc 0 q_cap) := by
        intro x hx y hy hxy
        have hx' : (M.m : ℝ) * x ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg M.m_pos_real.le hx.1, by
            have := hx.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        have hy' : (M.m : ℝ) * y ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg M.m_pos_real.le hy.1, by
            have := hy.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact MR_antitoneOn M P (by rw [ha]; exact hpsi_mono) hx' hy'
          (mul_le_mul_of_nonneg_left hxy M.m_pos_real.le)
      have hh_int : IntervalIntegrable h volume 0 q_cap := by
        have ht_int : IntervalIntegrable (fun q => D.t q - q) volume 0 q_cap :=
          ((D.ht_mono.mono (Icc_subset_Icc_right hqcD)).mono (by rw [uIcc_of_le hqc0])).intervalIntegrable.sub
            continuous_id.continuousOn.intervalIntegrable
        have hwt : ContinuousOn (fun q => ((M.n : ℝ) - 1) * (1 - q) ^ (M.n - 2)) (uIcc 0 q_cap) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).continuousOn
        convert ht_int.continuousOn_mul hwt using 1; ext q; dsimp [h]; ring
      have hH_le : ∀ q ∈ Icc (0 : ℝ) q_cap, ∫ u in (0 : ℝ)..q, h u ≤ 0 := by
        intro q hq
        have hcongr : ∫ u in (0 : ℝ)..q, h u =
            ((M.n : ℝ) - 1) * ∫ u in (0 : ℝ)..q, (D.t u - u) * (1 - u) ^ (M.n - 2) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr; intro u _; dsimp [h]; ring
        rw [hcongr]
        exact mul_nonpos_of_nonneg_of_nonpos M.n_sub_one_pos_real.le
          (D.hborder q ⟨hq.1, hq.2.trans hqcD⟩)
      have hH_end : ∫ q in (0 : ℝ)..q_cap, h q = excessSupply M D.t q_cap := by
        unfold excessSupply
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro q _; dsimp [h]; ring
      have hint_lhs : IntervalIntegrable
          (fun q => (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q) volume 0 q_cap := by
        have ht_i := (monotoneOn_cournot_integrable M D.hq0_mem.1 P D.ht_mono D.hdom).mono_set
          (by rw [uIcc_of_le hqc0, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_right hqcD)
        have hid_i := monotoneOn_cournot_integrable M hqc0 P (fun _ _ _ _ h => h) fun q hq => by
          have harg : q + ((M.m : ℝ) - 1) * q = (M.m : ℝ) * q := by ring
          rw [harg]
          exact ⟨mul_nonneg M.m_pos_real.le hq.1, by
            have := hq.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact (ht_i.sub hid_i).congr fun q _ => by ring
      have hϱh_int : IntervalIntegrable (fun q => (M.n : ℝ) * (ϱ q * h q)) volume 0 q_cap :=
        (hh_int.continuousOn_mul (by rwa [uIcc_of_le hqc0])).const_mul (M.n : ℝ)
      calc ∫ q in (0 : ℝ)..q_cap, (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q
          ≤ ∫ q in (0 : ℝ)..q_cap, (M.n : ℝ) * (ϱ q * h q) := by
            apply intervalIntegral.integral_mono_on hqc0 hint_lhs hϱh_int
            intro q hq
            have hmq : (M.m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg M.m_pos_real.le hq.1, by
                have := hq.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
            have htan := cm_tangent_bound_diag M P (by rw [ha]; exact hpsi_mono)
              (D.hdom q ⟨hq.1, hq.2.trans hqcD⟩) hmq
            have hW := cm_W_nonneg M (hq.2.trans hqc1)
            calc (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q
                ≤ (ϱ q * (D.t q - q)) * M.W q := mul_le_mul_of_nonneg_right htan hW
              _ = (M.n : ℝ) * (ϱ q * h q) := by dsimp [h, Market.W]; ring
        _ = (M.n : ℝ) * ∫ q in (0 : ℝ)..q_cap, ϱ q * h q := intervalIntegral.integral_const_mul _ _
        _ ≤ (M.n : ℝ) * (ϱ q_cap * ∫ q in (0 : ℝ)..q_cap, h q) :=
            mul_le_mul_of_nonneg_left
              (cm_integral_antitone_mul_le hqc0 hϱ_cont hϱ_anti hh_int hH_le) M.n_pos_real.le
        _ = (M.n : ℝ) * MR M P ((M.m : ℝ) * q_cap) * excessSupply M D.t q_cap := by
            rw [hH_end]; dsimp [ϱ]; ring
    rcases le_or_gt D.q0 q_s with hle_qs | hgt_qs
    · -- Case 1: `D.q0 ≤ q_s < q_ρ` -> Lemma S5.1
      have hbd := lem_bottom_boundary_bound M P ha hρ0 hρ1 D (hle_qs.trans hqs_ioo.2.le)
      have htan := htan_prefix D.q0 D.hq0_mem.1 le_rfl hle_qs
      have hE_np : excessSupply M D.t D.q0 ≤ 0 := by
        unfold excessSupply
        exact mul_nonpos_of_nonneg_of_nonpos M.n_sub_one_pos_real.le
          (D.hborder D.q0 ⟨D.hq0_mem.1, le_rfl⟩)
      have hMR_ge_ρ : ρ ≤ MR M P ((M.m : ℝ) * D.q0) := hMR_ge D.q0 ⟨D.hq0_mem.1, hle_qs⟩
      have hcancel : (M.n : ℝ) * MR M P ((M.m : ℝ) * D.q0) * excessSupply M D.t D.q0 -
          (M.n : ℝ) * ρ * (excessSupply M D.t D.q0 + D.B) ≤ 0 := by
        have h1 : (MR M P ((M.m : ℝ) * D.q0) - ρ) * excessSupply M D.t D.q0 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hMR_ge_ρ) hE_np
        have h2 : 0 ≤ (M.n : ℝ) * ρ * D.B := mul_nonneg (mul_nonneg M.n_pos_real.le hρ0) D.hB_nn
        nlinarith [M.n_pos_real]
      have htail_nn : 0 ≤ ∫ q in D.q0..q_ρ, q * (P.P ((M.m : ℝ) * q) - ρ) * M.W q := by
        apply intervalIntegral.integral_nonneg (hle_qs.trans hqs_ioo.2.le)
        intro q hq
        have hmq_mem : (M.m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg M.m_pos_real.le (D.hq0_mem.1.trans hq.1), by
            have := hq.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        have hmqρ_mem : (M.m : ℝ) * q_ρ ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg M.m_pos_real.le (qRhoM_pos M hρ1).le, by
            have := hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        have hP_ge_ρ : ρ ≤ P.P ((M.m : ℝ) * q) := by
          have hP_end : P.P ((M.m : ℝ) * q_ρ) = ρ := by
            dsimp [q_ρ]; unfold qRhoM
            rw [ha, max_eq_left hρ0, mul_div_cancel₀ _ M.m_pos_real.ne', P.hP_left ρ (by rw [ha]; exact ⟨hρ0, hρ1.le⟩)]
          rw [← hP_end]
          exact P.hP_strictAnti.antitoneOn hmq_mem hmqρ_mem (mul_le_mul_of_nonneg_left hq.2 M.m_pos_real.le)
        exact mul_nonneg (mul_nonneg (D.hq0_mem.1.trans hq.1) (sub_nonneg.mpr hP_ge_ρ))
          (cm_W_nonneg M (hq.2.trans (qRhoM_le_one M hρ1.le)))
      have hpow_bd : ρ * ((1 - q_ρ) ^ M.n - (1 - D.t0) ^ M.n) ≤
          (M.n : ℝ) * (1 + ρ) * (1 - q_s) ^ (M.n - 1) := by
        have h1 : (1 - q_ρ) ^ M.n - (1 - D.t0) ^ M.n ≤ (1 - q_s) ^ (M.n - 1) := by
          have hnn_t0 : 0 ≤ (1 - D.t0) ^ M.n := pow_nonneg (by linarith [D.ht0_mem.2]) _
          have hle1 : (1 - q_ρ) ^ M.n ≤ (1 - q_s) ^ M.n :=
            pow_le_pow_left₀ (by linarith [qRhoM_le_one M hρ1.le]) (by linarith [hqs_ioo.2]) _
          have hle2 : (1 - q_s) ^ M.n ≤ (1 - q_s) ^ (M.n - 1) := by
            have hsucc : M.n = (M.n - 1) + 1 := by have := M.hn; omega
            rw [hsucc, pow_succ]
            exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) (by linarith [hqs_ioo.1])
          linarith
        have h2 : ρ * (1 - q_s) ^ (M.n - 1) ≤ (M.n : ℝ) * (1 + ρ) * (1 - q_s) ^ (M.n - 1) := by
          have hnn : 0 ≤ (1 - q_s) ^ (M.n - 1) := pow_nonneg (by linarith) _
          have hn2 : (2 : ℝ) ≤ M.n := by exact_mod_cast M.hn
          have hcoef : ρ ≤ (M.n : ℝ) * (1 + ρ) := by nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hnn
        exact (mul_le_mul_of_nonneg_left h1 hρ0).trans h2
      linarith
    · -- Case 2: `q_s < D.q0` -> split integrals at `q_s`
      have htan := htan_prefix q_s hqs_ioo.1.le hgt_qs.le le_rfl
      rw [hMR_qs] at htan
      have hE_np : excessSupply M D.t q_s ≤ 0 := by
        unfold excessSupply
        exact mul_nonpos_of_nonneg_of_nonpos M.n_sub_one_pos_real.le
          (D.hborder q_s ⟨hqs_ioo.1.le, hgt_qs.le⟩)
      have hprefix_np : ∫ q in (0 : ℝ)..q_s,
          (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q ≤ 0 :=
        htan.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg M.n_pos_real.le hρ0) hE_np)
      have hint_t_full := monotoneOn_cournot_integrable M D.hq0_mem.1 P D.ht_mono D.hdom
      have hint_t_0 := hint_t_full.mono_set
        (by rw [uIcc_of_le hqs_ioo.1.le, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_right hgt_qs.le)
      have hint_t_tail := hint_t_full.mono_set
        (by rw [uIcc_of_le hgt_qs.le, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_left hqs_ioo.1.le)
      have hsplit_t := intervalIntegral.integral_add_adjacent_intervals hint_t_0 hint_t_tail
      have hint_id_full := monotoneOn_cournot_integrable M (qRhoM_pos M hρ1).le P
        (fun _ _ _ _ h => h) fun q hq => by
          have harg : q + ((M.m : ℝ) - 1) * q = (M.m : ℝ) * q := by ring
          rw [harg]
          exact ⟨mul_nonneg M.m_pos_real.le hq.1, by
            have := hq.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
      have hint_id_0 := hint_id_full.mono_set
        (by rw [uIcc_of_le hqs_ioo.1.le, uIcc_of_le (qRhoM_pos M hρ1).le]; exact Icc_subset_Icc_right hqs_ioo.2.le)
      have hint_id_tail := hint_id_full.mono_set
        (by rw [uIcc_of_le hqs_ioo.2.le, uIcc_of_le (qRhoM_pos M hρ1).le]; exact Icc_subset_Icc_left hqs_ioo.1.le)
      have hsplit_id := intervalIntegral.integral_add_adjacent_intervals hint_id_0 hint_id_tail
      have hsub_0 : (∫ q in (0 : ℝ)..q_s, M.cournotRev P.P (D.t q) q * M.W q) -
          (∫ q in (0 : ℝ)..q_s, M.cournotRev P.P q q * M.W q) =
          ∫ q in (0 : ℝ)..q_s, (M.cournotRev P.P (D.t q) q - M.cournotRev P.P q q) * M.W q := by
        rw [← intervalIntegral.integral_sub hint_t_0 hint_id_0]
        apply intervalIntegral.integral_congr; intro q _; ring
      have hid_tail_nn : 0 ≤ ∫ q in q_s..q_ρ, M.cournotRev P.P q q * M.W q := by
        apply intervalIntegral.integral_nonneg hqs_ioo.2.le
        intro q hq
        have hmq : q + ((M.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
          have harg : q + ((M.m : ℝ) - 1) * q = (M.m : ℝ) * q := by ring
          rw [harg]
          exact ⟨mul_nonneg M.m_pos_real.le (hqs_ioo.1.le.trans hq.1), by
            have := hq.2.trans hqρ_le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact mul_nonneg (mul_nonneg (hqs_ioo.1.le.trans hq.1) (M.ha0.trans (P.hP_mem _ hmq).1))
          (cm_W_nonneg M (hq.2.trans (qRhoM_le_one M hρ1.le)))
      have ht_tail_le : ∫ q in q_s..D.q0, M.cournotRev P.P (D.t q) q * M.W q ≤
          (M.n : ℝ) * (1 - q_s) ^ (M.n - 1) := by
        calc ∫ q in q_s..D.q0, M.cournotRev P.P (D.t q) q * M.W q
            ≤ ∫ q in q_s..D.q0, M.W q := by
              apply intervalIntegral.integral_mono_on hgt_qs.le hint_t_tail
                ((cm_W_continuous M).intervalIntegrable _ _)
              intro q hq
              have hqD : q ∈ Icc (0 : ℝ) D.q0 := ⟨hqs_ioo.1.le.trans hq.1, hq.2⟩
              have hP := P.hP_mem _ (D.hdom q hqD)
              have hPi : M.cournotRev P.P (D.t q) q ≤ 1 := by
                unfold Market.cournotRev
                calc D.t q * P.P (D.t q + ((M.m : ℝ) - 1) * q) ≤ 1 * 1 :=
                      mul_le_mul ((D.ht_bounds q hqD).2.trans D.ht0_mem.2) hP.2
                        (M.ha0.trans hP.1) zero_le_one
                  _ = 1 := one_mul 1
              nlinarith [cm_W_nonneg M (hq.2.trans D.hq0_mem.2)]
          _ = (M.n : ℝ) * ((1 - q_s) ^ (M.n - 1) - (1 - D.q0) ^ (M.n - 1)) := integral_W_eq M
          _ ≤ (M.n : ℝ) * (1 - q_s) ^ (M.n - 1) := by
              have : 0 ≤ (1 - D.q0) ^ (M.n - 1) := pow_nonneg (by linarith [D.hq0_mem.2]) _
              nlinarith [M.n_pos_real]
      have hbd_top : (M.n : ℝ) * ρ * D.t0 * (1 - D.q0) ^ (M.n - 1) ≤
          (M.n : ℝ) * ρ * (1 - q_s) ^ (M.n - 1) := by
        have hpow : (1 - D.q0) ^ (M.n - 1) ≤ (1 - q_s) ^ (M.n - 1) :=
          pow_le_pow_left₀ (by linarith [D.hq0_mem.2]) (by linarith) _
        have hmul : D.t0 * (1 - D.q0) ^ (M.n - 1) ≤ 1 * (1 - q_s) ^ (M.n - 1) :=
          mul_le_mul D.ht0_mem.2 hpow (pow_nonneg (by linarith [D.hq0_mem.2]) _) zero_le_one
        rw [one_mul] at hmul
        calc (M.n : ℝ) * ρ * D.t0 * (1 - D.q0) ^ (M.n - 1)
            = (M.n : ℝ) * ρ * (D.t0 * (1 - D.q0) ^ (M.n - 1)) := by ring
          _ ≤ (M.n : ℝ) * ρ * (1 - q_s) ^ (M.n - 1) :=
              mul_le_mul_of_nonneg_left hmul (mul_nonneg M.n_pos_real.le hρ0)
      have hbase_bd_nn : 0 ≤ (M.n : ℝ) * ρ * q_ρ * (1 - q_ρ) ^ (M.n - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg M.n_pos_real.le hρ0) (qRhoM_pos M hρ1).le)
          (pow_nonneg (by linarith [qRhoM_le_one M hρ1.le]) _)
      unfold pathRev
      simp only [id_eq, sub_zero]
      linarith [hprefix_np, hsplit_t, hsplit_id, hsub_0, hid_tail_nn, ht_tail_le, hbd_top,
                hbase_bd_nn, D.hell_nn]
  refine ⟨hmain, ?_⟩
  unfold epsBIC
  have hne : {g : ℝ | ∃ D : BICDeviation M ρ,
      g = pathRev M P.P ρ D.q0 D.t0 D.ell D.t -
          pathRev M P.P ρ (qRhoM M ρ) (qRhoM M ρ) 0 id}.Nonempty :=
    ⟨0, bicDeviation_baseline M ρ hρ1.le, by simp [bicDeviation_baseline]⟩
  apply csSup_le hne
  rintro g ⟨D, rfl⟩
  exact hmain D

/-- **Theorem S5.2 / Theorem 7(i) at `ρ = 0` (`thm_eps_zero_bic_upper`)**:
For every `n ≥ 2`, `epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0 ≤ n * A(v_m*)^(n - 1)`. -/
theorem thm_eps_zero_bic_upper (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) (n : ℕ) (hn : 2 ≤ n) :
    epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0 ≤
      (n : ℝ) * M.A (vStar M) ^ (n - 1) := by
  let Mn := M.withBuyers n hn
  let Pn := P.withBuyers n hn
  have h := (thm_eps_rho_bic_upper Mn Pn ha hpsi_mono le_rfl zero_lt_one).2
  have hq : qStarRho Mn Pn 0 = qStarM M := by
    rw [qStarRho_zero Mn Pn ha hpsi_mono]; rfl
  have h1q : 1 - qStarM M = M.A (vStar M) := (qStarM_spec M P ha hpsi_mono).2.1
  rw [hq, h1q, add_zero, mul_one] at h
  exact h

/-- **Sharper `O(A(v_m*)^n)` Upper Bound under Assumption 2 (`SmoothMarket`)**
(Theorem S5.2 / Theorem 7(i)): at `ρ = 0`, there exists `C > 0` independent of `n` such that
`epsBIC ≤ C * A(v_m*)^n` and `epsHier ≤ C * A(v_m*)^n` for EVERY `n ≥ 2`. -/
theorem thm_eps_zero_smooth_upper (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) (hpsi_mono : MonotoneOn SM.toMarket.psi (Icc 0 1)) :
    ∃ C > 0, ∀ (n : ℕ) (hn : 2 ≤ n),
      epsBIC (SM.toMarket.withBuyers n hn) (P.withBuyers n hn) 0 ≤
        C * SM.toMarket.A (vStar SM.toMarket) ^ n ∧
      epsHier (SM.toMarket.withBuyers n hn) 0 le_rfl zero_lt_one ≤
        C * SM.toMarket.A (vStar SM.toMarket) ^ n := by
  let M := SM.toMarket
  -- Lipschitz constant `L` for `MR M P` on `[0, 1]`
  let mrDeriv : ℝ → ℝ := fun z =>
    -(((SM.m : ℝ) + 1 - curvatureE SM (P.P z)) / (SM.m : ℝ)) / SM.f (P.P z)
  have hmrDeriv_cont : ContinuousOn mrDeriv (Icc 0 1) := by
    refine (((continuousOn_const.sub ((curvatureE_continuousOn SM).comp P.hP_cont
        (fun z hz => P.hP_mem z hz))).div_const _).neg).div
      (SM.hf_cont.comp P.hP_cont (fun z hz => P.hP_mem z hz)) ?_
    intro z hz; exact (SM.hf_pos _ (P.hP_mem z hz)).ne'
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hmrDeriv_cont
  set L := max L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMR_lip : ∀ z₁ ∈ Icc (0 : ℝ) 1, ∀ z₂ ∈ Icc (0 : ℝ) 1, z₁ ≤ z₂ →
      MR M P z₁ - MR M P z₂ ≤ L * (z₂ - z₁) := by
    intro z₁ hz₁ z₂ hz₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    have hdiff : DifferentiableOn ℝ (MR M P) (Ioo z₁ z₂) := by
      intro z hz
      have hz01 : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hz₁.1 hz.1, lt_of_lt_of_le hz.2 hz₂.2⟩
      have hPz_oo : P.P z ∈ Ioo SM.a 1 := by
        constructor
        · rw [← P.hP_one]; exact P.hP_strictAnti (Ioo_subset_Icc_self hz01) (right_mem_Icc.mpr zero_le_one) hz01.2
        · rw [← P.hP_zero]; exact P.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hz01) hz01.1
      have h1 := (smooth_psi_hasDerivAt SM hPz_oo).comp z (P.hP_deriv_open z hz01)
      exact h1.differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn (MR M P) (Icc z₁ z₂) :=
      (MR_continuousOn M P).mono (Icc_subset_Icc hz₁.1 hz₂.2)
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (MR M P) hlt hcont hdiff
    have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hz₁.1 hc.1, lt_of_lt_of_le hc.2 hz₂.2⟩
    have hPc_oo : P.P c ∈ Ioo SM.a 1 := by
      constructor
      · rw [← P.hP_one]; exact P.hP_strictAnti (Ioo_subset_Icc_self hc01) (right_mem_Icc.mpr zero_le_one) hc01.2
      · rw [← P.hP_zero]; exact P.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hc01) hc01.1
    have hderiv_c : HasDerivAt (MR M P) (mrDeriv c) c := by
      have h1 := (smooth_psi_hasDerivAt SM hPc_oo).comp c (P.hP_deriv_open c hc01)
      have hdeq : (((SM.m : ℝ) + 1 - curvatureE SM (P.P c)) / (SM.m : ℝ)) * (-1 / SM.f (P.P c)) = mrDeriv c := by
        dsimp only [mrDeriv]; ring
      rwa [hdeq] at h1
    have hbd_c : |mrDeriv c| ≤ L := by
      have hnorm := hL₀ c (Ioo_subset_Icc_self hc01)
      rw [Real.norm_eq_abs] at hnorm
      exact hnorm.trans (le_max_left _ _)
    have hneg_ge : -L ≤ deriv (MR M P) c := by
      rw [hderiv_c.deriv]; exact (abs_le.mp hbd_c).1
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hneg_ge
    linarith
  obtain ⟨hv_ioo, _, _, _⟩ := vStar_spec M ha hpsi_mono
  obtain ⟨hq_ioo, h1q, hA_ioo, hMR0, _, _⟩ := qStarM_spec M P ha hpsi_mono
  have hA0_lt : M.A 0 < M.A (vStar M) := by
    have hv_icc : vStar M ∈ Icc M.a 1 := by rw [ha]; exact Ioo_subset_Icc_self hv_ioo
    exact M.A_strictMonoOn (by rw [ha]; exact left_mem_Icc.mpr zero_le_one) hv_icc hv_ioo.1
  have hA0_pos : 0 < M.A 0 := M.A_pos zero_le_one
  set C : ℝ := L + 1 / (M.A (vStar M) - M.A 0)
  have hC_pos : 0 < C := add_pos hL_pos (div_pos one_pos (sub_pos.mpr hA0_lt))
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  let Mn := M.withBuyers n hn
  let Pn := P.withBuyers n hn
  have hA_eq : Mn.A (vStar M) = M.A (vStar M) := rfl
  have hbic : epsBIC Mn Pn 0 ≤ C * M.A (vStar M) ^ n := by
    unfold epsBIC
    have hne : {g : ℝ | ∃ D : BICDeviation Mn 0,
        g = pathRev Mn Pn.P 0 D.q0 D.t0 D.ell D.t -
            pathRev Mn Pn.P 0 (qRhoM Mn 0) (qRhoM Mn 0) 0 id}.Nonempty :=
      ⟨0, bicDeviation_baseline Mn 0 zero_le_one, by simp [bicDeviation_baseline]⟩
    apply csSup_le hne
    rintro g ⟨D, rfl⟩
    set q_s := qStarM M
    have hq_ρ : qRhoM Mn 0 = 1 / (M.m : ℝ) := qRhoM_zero_of_a_zero Mn ha
    rw [hq_ρ]
    -- Case `D.q0 ≤ q_s`: `≤ 0` via tangent bound + Abel IBP
    have htan_prefix : ∀ q_cap : ℝ, 0 ≤ q_cap → q_cap ≤ D.q0 → q_cap ≤ q_s →
        ∫ q in (0 : ℝ)..q_cap, (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q ≤ 0 := by
      intro q_cap hqc0 hqcD hqcs
      have hqc_invm : q_cap ≤ 1 / (M.m : ℝ) := hqcs.trans hq_ioo.2.le
      have hqc1 : q_cap ≤ 1 := hqc_invm.trans (inv_m_le_one M)
      let ϱ : ℝ → ℝ := fun q => MR Mn Pn ((Mn.m : ℝ) * q)
      let h : ℝ → ℝ := fun q => ((Mn.n : ℝ) - 1) * (D.t q - q) * (1 - q) ^ (Mn.n - 2)
      have hϱ_cont : ContinuousOn ϱ (Icc 0 q_cap) := by
        refine (MR_continuousOn Mn Pn).comp (continuous_const.mul continuous_id).continuousOn ?_
        intro q hq
        exact ⟨mul_nonneg Mn.m_pos_real.le hq.1, by
          have := hq.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
      have hϱ_anti : AntitoneOn ϱ (Icc 0 q_cap) := by
        intro x hx y hy hxy
        have hx' : (Mn.m : ℝ) * x ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg Mn.m_pos_real.le hx.1, by
            have := hx.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        have hy' : (Mn.m : ℝ) * y ∈ Icc (0 : ℝ) 1 :=
          ⟨mul_nonneg Mn.m_pos_real.le hy.1, by
            have := hy.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact MR_antitoneOn Mn Pn (by rw [show Mn.a = 0 from ha]; exact hpsi_mono) hx' hy'
          (mul_le_mul_of_nonneg_left hxy Mn.m_pos_real.le)
      have hh_int : IntervalIntegrable h volume 0 q_cap := by
        have ht_int : IntervalIntegrable (fun q => D.t q - q) volume 0 q_cap :=
          ((D.ht_mono.mono (Icc_subset_Icc_right hqcD)).mono (by rw [uIcc_of_le hqc0])).intervalIntegrable.sub
            continuous_id.continuousOn.intervalIntegrable
        have hwt : ContinuousOn (fun q => ((Mn.n : ℝ) - 1) * (1 - q) ^ (Mn.n - 2)) (uIcc 0 q_cap) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).continuousOn
        convert ht_int.continuousOn_mul hwt using 1; ext q; dsimp [h]; ring
      have hH_le : ∀ q ∈ Icc (0 : ℝ) q_cap, ∫ u in (0 : ℝ)..q, h u ≤ 0 := by
        intro q hq
        have hcongr : ∫ u in (0 : ℝ)..q, h u =
            ((Mn.n : ℝ) - 1) * ∫ u in (0 : ℝ)..q, (D.t u - u) * (1 - u) ^ (Mn.n - 2) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr; intro u _; dsimp [h]; ring
        rw [hcongr]
        exact mul_nonpos_of_nonneg_of_nonpos Mn.n_sub_one_pos_real.le
          (D.hborder q ⟨hq.1, hq.2.trans hqcD⟩)
      have hint_lhs : IntervalIntegrable
          (fun q => (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q) volume 0 q_cap := by
        have ht_i := (monotoneOn_cournot_integrable Mn D.hq0_mem.1 Pn D.ht_mono D.hdom).mono_set
          (by rw [uIcc_of_le hqc0, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_right hqcD)
        have hid_i := monotoneOn_cournot_integrable Mn hqc0 Pn (fun _ _ _ _ h => h) fun q hq => by
          have harg : q + ((Mn.m : ℝ) - 1) * q = (Mn.m : ℝ) * q := by ring
          rw [harg]
          exact ⟨mul_nonneg Mn.m_pos_real.le hq.1, by
            have := hq.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact (ht_i.sub hid_i).congr fun q _ => by ring
      have hϱh_int : IntervalIntegrable (fun q => (Mn.n : ℝ) * (ϱ q * h q)) volume 0 q_cap :=
        (hh_int.continuousOn_mul (by rwa [uIcc_of_le hqc0])).const_mul (Mn.n : ℝ)
      have hϱ_nn : 0 ≤ ϱ q_cap := (qStarM_spec M P ha hpsi_mono).2.2.2.2.1 q_cap ⟨hqc0, hqcs⟩
      calc ∫ q in (0 : ℝ)..q_cap, (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q
          ≤ ∫ q in (0 : ℝ)..q_cap, (Mn.n : ℝ) * (ϱ q * h q) := by
            apply intervalIntegral.integral_mono_on hqc0 hint_lhs hϱh_int
            intro q hq
            have hmq : (Mn.m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg Mn.m_pos_real.le hq.1, by
                have := hq.2.trans hqc_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
            have htan := cm_tangent_bound_diag Mn Pn (by rw [show Mn.a = 0 from ha]; exact hpsi_mono)
              (D.hdom q ⟨hq.1, hq.2.trans hqcD⟩) hmq
            have hW := cm_W_nonneg Mn (hq.2.trans hqc1)
            calc (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q
                ≤ (ϱ q * (D.t q - q)) * Mn.W q := mul_le_mul_of_nonneg_right htan hW
              _ = (Mn.n : ℝ) * (ϱ q * h q) := by dsimp [h, Market.W]; ring
        _ = (Mn.n : ℝ) * ∫ q in (0 : ℝ)..q_cap, ϱ q * h q := intervalIntegral.integral_const_mul _ _
        _ ≤ (Mn.n : ℝ) * (ϱ q_cap * ∫ q in (0 : ℝ)..q_cap, h q) :=
            mul_le_mul_of_nonneg_left
              (cm_integral_antitone_mul_le hqc0 hϱ_cont hϱ_anti hh_int hH_le) Mn.n_pos_real.le
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos Mn.n_pos_real.le
              (mul_nonpos_of_nonneg_of_nonpos hϱ_nn (hH_le q_cap ⟨hqc0, le_rfl⟩))
    have hint_t_full := monotoneOn_cournot_integrable Mn D.hq0_mem.1 Pn D.ht_mono D.hdom
    have hint_id_full := monotoneOn_cournot_integrable Mn (inv_m_pos M).le Pn
      (fun _ _ _ _ h => h) fun q hq => by
        have harg : q + ((Mn.m : ℝ) - 1) * q = (Mn.m : ℝ) * q := by ring
        rw [harg]
        exact ⟨mul_nonneg Mn.m_pos_real.le hq.1, by
          have := hq.2; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
    rcases le_or_gt D.q0 q_s with hle_qs | hgt_qs
    · have h0 := htan_prefix D.q0 D.hq0_mem.1 le_rfl hle_qs
      have hint_id_0 := hint_id_full.mono_set
        (by rw [uIcc_of_le D.hq0_mem.1, uIcc_of_le (inv_m_pos M).le]
            exact Icc_subset_Icc_right (hle_qs.trans hq_ioo.2.le))
      have hint_id_tail := hint_id_full.mono_set
        (by rw [uIcc_of_le (hle_qs.trans hq_ioo.2.le), uIcc_of_le (inv_m_pos M).le]
            exact Icc_subset_Icc_left D.hq0_mem.1)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_id_0 hint_id_tail
      have hsub : (∫ q in (0 : ℝ)..D.q0, Mn.cournotRev Pn.P (D.t q) q * Mn.W q) -
          (∫ q in (0 : ℝ)..D.q0, Mn.cournotRev Pn.P q q * Mn.W q) =
          ∫ q in (0 : ℝ)..D.q0, (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q := by
        rw [← intervalIntegral.integral_sub hint_t_full hint_id_0]
        apply intervalIntegral.integral_congr; intro q _; ring
      have htail_nn : 0 ≤ ∫ q in D.q0..(1 / (M.m : ℝ)), Mn.cournotRev Pn.P q q * Mn.W q := by
        apply intervalIntegral.integral_nonneg (hle_qs.trans hq_ioo.2.le)
        intro q hq
        have hmq : q + ((Mn.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
          have harg : q + ((Mn.m : ℝ) - 1) * q = (Mn.m : ℝ) * q := by ring
          rw [harg]
          exact ⟨mul_nonneg Mn.m_pos_real.le (D.hq0_mem.1.trans hq.1), by
            have := hq.2; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact mul_nonneg (mul_nonneg (D.hq0_mem.1.trans hq.1) (Mn.ha0.trans (Pn.hP_mem _ hmq).1))
          (cm_W_nonneg Mn (hq.2.trans (inv_m_le_one M)))
      have hrhs_nn : 0 ≤ C * M.A (vStar M) ^ n := mul_nonneg hC_pos.le (pow_nonneg hA_ioo.1.le _)
      unfold pathRev
      simp only [mul_zero, zero_mul, zero_add, sub_zero, id_eq]
      linarith [h0, hsplit, hsub, htail_nn, D.hell_nn, hrhs_nn]
    · -- `q_s < D.q0`: split at `q_s` and `q_hat := min D.q0 (1 / m)`
      set q_hat := min D.q0 (1 / (M.m : ℝ))
      have hqs_le_qh : q_s ≤ q_hat := le_min hgt_qs.le hq_ioo.2.le
      have hqh_le_D : q_hat ≤ D.q0 := min_le_left _ _
      have hqh_le_invm : q_hat ≤ 1 / (M.m : ℝ) := min_le_right _ _
      have h0 := htan_prefix q_s hq_ioo.1.le hgt_qs.le le_rfl
      -- Middle piece `[q_s, q_hat]`: `≤ L * A(v_m*)^n`
      have hmid_le : ∫ q in q_s..q_hat,
          (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q ≤
          L * M.A (vStar M) ^ n := by
        have ht_mid := hint_t_full.mono_set
          (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc hq_ioo.1.le hqh_le_D)
        have hid_mid := hint_id_full.mono_set
          (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le (inv_m_pos M).le]; exact Icc_subset_Icc hq_ioo.1.le hqh_le_invm)
        have hdiff_mid : IntervalIntegrable
            (fun q => (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q) volume q_s q_hat :=
          (ht_mid.sub hid_mid).congr fun q _ => by ring
        have hlin_int : IntervalIntegrable (fun q => L * ((q - q_s) * Mn.W q)) volume q_s q_hat :=
          (((continuous_id.sub continuous_const).mul (cm_W_continuous Mn)).const_mul L).intervalIntegrable _ _
        calc ∫ q in q_s..q_hat, (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q
            ≤ ∫ q in q_s..q_hat, L * ((q - q_s) * Mn.W q) := by
              apply intervalIntegral.integral_mono_on hqs_le_qh hdiff_mid hlin_int
              intro q hq
              have hqD : q ∈ Icc (0 : ℝ) D.q0 := ⟨hq_ioo.1.le.trans hq.1, hq.2.trans hqh_le_D⟩
              have hmq_le1 : (M.m : ℝ) * q ≤ 1 := by
                have := hq.2.trans hqh_le_invm; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this
              have hmq_mem : (M.m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
                ⟨mul_nonneg M.m_pos_real.le (hq_ioo.1.le.trans hq.1), hmq_le1⟩
              have hmqs_mem : (M.m : ℝ) * q_s ∈ Icc (0 : ℝ) 1 :=
                ⟨mul_nonneg M.m_pos_real.le hq_ioo.1.le, by
                  have := hq_ioo.2.le; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
              have htan := cm_tangent_bound_diag Mn Pn (by rw [show Mn.a = 0 from ha]; exact hpsi_mono)
                (D.hdom q hqD) hmq_mem
              have hMR_eq : MR Mn Pn ((Mn.m : ℝ) * q) = MR M P ((M.m : ℝ) * q) := rfl
              rw [hMR_eq] at htan
              have hMR_np : MR M P ((M.m : ℝ) * q) ≤ 0 := by
                rcases eq_or_lt_of_le hq.1 with rfl | hgt
                · exact hMR0.le
                · exact ((qStarM_spec M P ha hpsi_mono).2.2.2.2.2 q ⟨hgt, hq.2.trans hqh_le_invm⟩).le
              have hlip := hMR_lip _ hmqs_mem _ hmq_mem (mul_le_mul_of_nonneg_left hq.1 M.m_pos_real.le)
              rw [hMR0, zero_sub] at hlip
              have hMR_bound : -MR M P ((M.m : ℝ) * q) ≤ L * ((M.m : ℝ) * (q - q_s)) := by linarith
              have hPi_bd : Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q ≤ L * (q - q_s) := by
                have h1 : MR M P ((M.m : ℝ) * q) * (D.t q - q) ≤ -q * MR M P ((M.m : ℝ) * q) := by
                  have := mul_nonpos_of_nonpos_of_nonneg hMR_np (D.ht_bounds q hqD).1
                  linarith
                have h2 : -q * MR M P ((M.m : ℝ) * q) ≤ q * (L * ((M.m : ℝ) * (q - q_s))) := by
                  have := mul_le_mul_of_nonneg_left hMR_bound (hq_ioo.1.le.trans hq.1)
                  linarith
                have h3 : q * (L * ((M.m : ℝ) * (q - q_s))) = ((M.m : ℝ) * q) * (L * (q - q_s)) := by ring
                have h4 : ((M.m : ℝ) * q) * (L * (q - q_s)) ≤ 1 * (L * (q - q_s)) :=
                  mul_le_mul_of_nonneg_right hmq_le1 (mul_nonneg hL_pos.le (sub_nonneg.mpr hq.1))
                linarith
              calc (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q
                  ≤ (L * (q - q_s)) * Mn.W q :=
                    mul_le_mul_of_nonneg_right hPi_bd (cm_W_nonneg Mn (hq.2.trans (hqh_le_invm.trans (inv_m_le_one M))))
                _ = L * ((q - q_s) * Mn.W q) := by ring
          _ = L * ∫ q in q_s..q_hat, (q - q_s) * Mn.W q := intervalIntegral.integral_const_mul _ _
          _ ≤ L * ∫ q in q_s..1, (q - q_s) * Mn.W q := by
              apply mul_le_mul_of_nonneg_left _ hL_pos.le
              have hsp : (∫ q in q_s..q_hat, (q - q_s) * Mn.W q) +
                  (∫ q in q_hat..1, (q - q_s) * Mn.W q) =
                  ∫ q in q_s..1, (q - q_s) * Mn.W q :=
                intervalIntegral.integral_add_adjacent_intervals
                  (((continuous_id.sub continuous_const).mul (cm_W_continuous Mn)).intervalIntegrable q_s q_hat)
                  (((continuous_id.sub continuous_const).mul (cm_W_continuous Mn)).intervalIntegrable q_hat 1)
              have hnn : 0 ≤ ∫ q in q_hat..1, (q - q_s) * Mn.W q :=
                intervalIntegral.integral_nonneg (hqh_le_invm.trans (inv_m_le_one M)) fun q hq =>
                  mul_nonneg (by linarith [hq.1, hqs_le_qh]) (cm_W_nonneg Mn hq.2)
              linarith
          _ = L * M.A (vStar M) ^ n := by
              rw [integral_q_sub_mul_W Mn q_s 1, sub_self]
              have hMn : Mn.n = n := rfl
              rw [hMn, zero_pow (by omega : n ≠ 0), zero_pow (by omega : n - 1 ≠ 0)]
              simp only [mul_zero, sub_zero, h1q]
      -- Tail piece `[q_hat, D.q0]`: `≤ (1 / (A(v_m*) - A(0))) * A(v_m*)^n`
      have htail_le : ∫ q in q_hat..D.q0, Mn.cournotRev Pn.P (D.t q) q * Mn.W q ≤
          (1 / (M.A (vStar M) - M.A 0)) * M.A (vStar M) ^ n := by
        rcases le_or_gt D.q0 (1 / (M.m : ℝ)) with hle_m | hgt_m
        · have hqh_eq : q_hat = D.q0 := min_eq_left hle_m
          rw [hqh_eq, intervalIntegral.integral_same]
          exact mul_nonneg (div_nonneg zero_le_one (sub_pos.mpr hA0_lt).le) (pow_nonneg hA_ioo.1.le _)
        · have hqh_eq : q_hat = 1 / (M.m : ℝ) := min_eq_right hgt_m.le
          rw [hqh_eq]
          have ht_tail := hint_t_full.mono_set
            (by rw [uIcc_of_le hgt_m.le, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_left (inv_m_pos M).le)
          have hstep1 : ∫ q in (1 / (M.m : ℝ))..D.q0, Mn.cournotRev Pn.P (D.t q) q * Mn.W q ≤
              (n : ℝ) * M.A 0 ^ (n - 1) := by
            calc ∫ q in (1 / (M.m : ℝ))..D.q0, Mn.cournotRev Pn.P (D.t q) q * Mn.W q
                ≤ ∫ q in (1 / (M.m : ℝ))..D.q0, Mn.W q := by
                  apply intervalIntegral.integral_mono_on hgt_m.le ht_tail
                    ((cm_W_continuous Mn).intervalIntegrable _ _)
                  intro q hq
                  have hqD : q ∈ Icc (0 : ℝ) D.q0 := ⟨(inv_m_pos M).le.trans hq.1, hq.2⟩
                  have hP := Pn.hP_mem _ (D.hdom q hqD)
                  have hPi : Mn.cournotRev Pn.P (D.t q) q ≤ 1 := by
                    unfold Market.cournotRev
                    calc D.t q * Pn.P (D.t q + ((Mn.m : ℝ) - 1) * q) ≤ 1 * 1 :=
                          mul_le_mul ((D.ht_bounds q hqD).2.trans D.ht0_mem.2) hP.2
                            (Mn.ha0.trans hP.1) zero_le_one
                      _ = 1 := one_mul 1
                  nlinarith [cm_W_nonneg Mn (hq.2.trans D.hq0_mem.2)]
              _ = (n : ℝ) * ((1 - 1 / (M.m : ℝ)) ^ (n - 1) - (1 - D.q0) ^ (n - 1)) := integral_W_eq Mn
              _ ≤ (n : ℝ) * M.A 0 ^ (n - 1) := by
                  have hA0_eq : M.A 0 = 1 - 1 / (M.m : ℝ) := by
                    unfold Market.A
                    have hMa : M.a = 0 := ha
                    have hFa : M.F 0 = 0 := by simpa [hMa] using M.hF_a
                    rw [hFa, sub_zero]
                  have hnn : 0 ≤ (1 - D.q0) ^ (n - 1) := pow_nonneg (by linarith [D.hq0_mem.2]) _
                  rw [hA0_eq]; nlinarith [Mn.n_pos_real]
          -- Elementary Bernoulli inequality: `n * A(0)^(n-1) ≤ (1 / (A(v*) - A(0))) * A(v*)^n`
          have hstep2 : (n : ℝ) * M.A 0 ^ (n - 1) ≤ (1 / (M.A (vStar M) - M.A 0)) * M.A (vStar M) ^ n := by
            set c := (M.A (vStar M) - M.A 0) / M.A 0
            have hc_pos : 0 < c := div_pos (sub_pos.mpr hA0_lt) hA0_pos
            have h1c : 1 + c = M.A (vStar M) / M.A 0 := by dsimp [c]; field_simp [hA0_pos.ne']; ring
            have hbern : 1 + (n : ℝ) * c ≤ (1 + c) ^ n := one_add_mul_le_pow (by linarith) n
            have hnc : (n : ℝ) * c ≤ (M.A (vStar M) / M.A 0) ^ n := by rw [← h1c]; linarith
            rw [div_pow] at hnc
            have hmul := (le_div_iff₀ (pow_pos hA0_pos n)).mp hnc
            have hpow_sp : M.A 0 ^ n = M.A 0 * M.A 0 ^ (n - 1) := by
              have hsucc : n = (n - 1) + 1 := by omega
              calc M.A 0 ^ n = M.A 0 ^ ((n - 1) + 1) := congrArg (M.A 0 ^ ·) hsucc
                _ = M.A 0 * M.A 0 ^ (n - 1) := pow_succ' _ _
            rw [hpow_sp] at hmul
            have hsimp : (n : ℝ) * c * (M.A 0 * M.A 0 ^ (n - 1)) =
                (M.A (vStar M) - M.A 0) * ((n : ℝ) * M.A 0 ^ (n - 1)) := by
              dsimp [c]; field_simp [hA0_pos.ne']
            rw [hsimp] at hmul
            rw [one_div_mul_eq_div, le_div_iff₀ (sub_pos.mpr hA0_lt)]
            linarith
          exact hstep1.trans hstep2
      -- Combine `[0, q_s]`, `[q_s, q_hat]`, `[q_hat, D.q0]`, and drop `-[q_hat, 1/m]`
      have ht_0 := hint_t_full.mono_set
        (by rw [uIcc_of_le hq_ioo.1.le, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_right hgt_qs.le)
      have ht_mid := hint_t_full.mono_set
        (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc hq_ioo.1.le hqh_le_D)
      have ht_tail := hint_t_full.mono_set
        (by rw [uIcc_of_le hqh_le_D, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_left (hq_ioo.1.le.trans hqs_le_qh))
      have hsp_t1 := intervalIntegral.integral_add_adjacent_intervals ht_0 ht_mid
      have hsp_t2 := intervalIntegral.integral_add_adjacent_intervals (ht_0.trans ht_mid) ht_tail
      have hid_0 := hint_id_full.mono_set
        (by rw [uIcc_of_le hq_ioo.1.le, uIcc_of_le (inv_m_pos M).le]; exact Icc_subset_Icc_right hq_ioo.2.le)
      have hid_mid := hint_id_full.mono_set
        (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le (inv_m_pos M).le]; exact Icc_subset_Icc hq_ioo.1.le hqh_le_invm)
      have hid_tail := hint_id_full.mono_set
        (by rw [uIcc_of_le hqh_le_invm, uIcc_of_le (inv_m_pos M).le]; exact Icc_subset_Icc_left (hq_ioo.1.le.trans hqs_le_qh))
      have hsp_i1 := intervalIntegral.integral_add_adjacent_intervals hid_0 hid_mid
      have hsp_i2 := intervalIntegral.integral_add_adjacent_intervals (hid_0.trans hid_mid) hid_tail
      have hsub_0 : (∫ q in (0 : ℝ)..q_s, Mn.cournotRev Pn.P (D.t q) q * Mn.W q) -
          (∫ q in (0 : ℝ)..q_s, Mn.cournotRev Pn.P q q * Mn.W q) =
          ∫ q in (0 : ℝ)..q_s, (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q := by
        rw [← intervalIntegral.integral_sub ht_0 hid_0]; apply intervalIntegral.integral_congr; intro q _; ring
      have hsub_mid : (∫ q in q_s..q_hat, Mn.cournotRev Pn.P (D.t q) q * Mn.W q) -
          (∫ q in q_s..q_hat, Mn.cournotRev Pn.P q q * Mn.W q) =
          ∫ q in q_s..q_hat, (Mn.cournotRev Pn.P (D.t q) q - Mn.cournotRev Pn.P q q) * Mn.W q := by
        rw [← intervalIntegral.integral_sub ht_mid hid_mid]; apply intervalIntegral.integral_congr; intro q _; ring
      have hid_tail_nn : 0 ≤ ∫ q in q_hat..(1 / (M.m : ℝ)), Mn.cournotRev Pn.P q q * Mn.W q := by
        apply intervalIntegral.integral_nonneg hqh_le_invm
        intro q hq
        have hmq : q + ((Mn.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
          have harg : q + ((Mn.m : ℝ) - 1) * q = (Mn.m : ℝ) * q := by ring
          rw [harg]
          exact ⟨mul_nonneg Mn.m_pos_real.le ((hq_ioo.1.le.trans hqs_le_qh).trans hq.1), by
            have := hq.2; rwa [le_div_iff₀ M.m_pos_real, mul_comm] at this⟩
        exact mul_nonneg (mul_nonneg ((hq_ioo.1.le.trans hqs_le_qh).trans hq.1) (Mn.ha0.trans (Pn.hP_mem _ hmq).1))
          (cm_W_nonneg Mn (hq.2.trans (inv_m_le_one M)))
      unfold pathRev
      simp only [mul_zero, zero_mul, zero_add, sub_zero, id_eq]
      dsimp only [C]
      linarith [h0, hmid_le, htail_le, hsp_t1, hsp_t2, hsp_i1, hsp_i2, hsub_0, hsub_mid, hid_tail_nn, D.hell_nn]
  exact ⟨hbic, (epsHier_le_epsBIC Mn Pn le_rfl zero_lt_one).2.trans hbic⟩

/-- **Exact Closed-Form Reserve Increase Realization (`SPA(r₁)` with `cutoffGtVisit`)**:
For ANY market `M`, any rival reserve `ρ ∈ [0, 1)`, and ANY cutoff `w ∈ (max ρ M.a, 1)`,
the explicit reserve `r₁ := w - (∫ v in ρ..w, FrivGt(w, v)^(n - 1)) / A(w)^(n - 1)` lies in
`(ρ, w)`, induces `cutoffGt M ρ r₁ = w`, makes `cutoffGtVisit M w` sequentially rational,
and yields exact seller revenue `pathRev M P.P ρ q0 t0 0 (reserveIncreasePath t0)` where
`t0 = (1 - M.F w) / M.m` and `q0 = (M.m * qRhoM M ρ - t0) / (M.m - 1)`. -/
theorem reserve_increase_realization (M : Market) (P : M.InverseDemand)
    {ρ w : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hw_lo : max ρ M.a < w) (hw_hi : w < 1) :
    let t0 := (1 - M.F w) / (M.m : ℝ)
    let q0 := ((M.m : ℝ) * qRhoM M ρ - t0) / ((M.m : ℝ) - 1)
    ∃ (r₁ : ℝ) (hr10 : 0 ≤ r₁) (hr11 : r₁ ≤ 1),
      ρ < r₁ ∧ r₁ < w ∧
      IsSR M (unilateralProfile M (SPA r₁ hr10 hr11) ρ hρ0 hρ1.le) (cutoffGtVisit M w) ∧
      sellerRev M (SPA r₁ hr10 hr11) (cutoffGtVisit M w) 0 =
        pathRev M P.P ρ q0 t0 0 (reserveIncreasePath t0) := by
  intro t0 q0
  have hρw : ρ < w := lt_of_le_of_lt (le_max_left _ _) hw_lo
  have haw : M.a < w := lt_of_le_of_lt (le_max_right _ _) hw_lo
  have hAw_pos : 0 < (M.A w) ^ (M.n - 1) := pow_pos (M.A_pos hw_hi.le) _
  let I := ∫ v in ρ..w, (FrivGt M w v) ^ (M.n - 1)
  have hI_cont : ContinuousOn (fun v => (FrivGt M w v) ^ (M.n - 1)) (Icc ρ w) :=
    ((FrivGt_continuousOn_v M w).pow (M.n - 1)).mono fun v hv => hv.2.trans hw_hi.le
  have hI_pos : 0 < I := by
    apply intervalIntegral.integral_pos hρw hI_cont
      (fun v hv => pow_nonneg (FrivGt_mem_Icc M hv.2 hw_hi.le).1 _)
      ⟨w, right_mem_Icc.mpr hρw.le, by rw [FrivGt_self]; exact hAw_pos⟩
  have hI_lt : I < (w - ρ) * (M.A w) ^ (M.n - 1) := by
    have hdiff_pos : 0 < ∫ v in ρ..w, ((M.A w) ^ (M.n - 1) - (FrivGt M w v) ^ (M.n - 1)) := by
      apply intervalIntegral.integral_pos hρw (continuousOn_const.sub hI_cont)
      · intro v hv
        have hle : FrivGt M w v ≤ M.A w := by
          unfold FrivGt
          have hF := M.F_monotoneOn_Iic (hv.2.trans hw_hi.le) hw_hi.le hv.2
          have : 0 ≤ (M.F w - M.F v) / ((M.m : ℝ) - 1) := div_nonneg (by linarith) M.m_sub_one_pos_real.le
          linarith
        exact sub_nonneg.mpr (pow_le_pow_left₀ (FrivGt_mem_Icc M hv.2 hw_hi.le).1 hle _)
      · refine ⟨(max ρ M.a + w) / 2, ⟨by linarith [le_max_left ρ M.a], by linarith⟩, ?_⟩
        have hmid_a : M.a ≤ (max ρ M.a + w) / 2 := by linarith [le_max_right ρ M.a]
        have hmid_lt : (max ρ M.a + w) / 2 < w := by linarith
        have hFlt : FrivGt M w ((max ρ M.a + w) / 2) < M.A w := by
          rw [← FrivGt_self M w]
          exact FrivGt_strictMono_v M ⟨hmid_a, hmid_lt.le.trans hw_hi.le⟩ ⟨haw.le, hw_hi.le⟩ hmid_lt
        exact sub_pos.mpr (pow_lt_pow_left₀ hFlt (FrivGt_mem_Icc M hmid_lt.le hw_hi.le).1
          (by have := M.hn; omega))
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hI_cont.intervalIntegrable_of_Icc hρw.le),
        intervalIntegral.integral_const, smul_eq_mul] at hdiff_pos
    linarith
  set r₁ := w - I / (M.A w) ^ (M.n - 1)
  have hρr1 : ρ < r₁ := by
    dsimp [r₁]; have := (div_lt_iff₀ hAw_pos).mpr hI_lt; linarith
  have hr1w : r₁ < w := by
    dsimp [r₁]; have := div_pos hI_pos hAw_pos; linarith
  have hr10 : 0 ≤ r₁ := hρ0.trans hρr1.le
  have hr11 : r₁ ≤ 1 := hr1w.le.trans hw_hi.le
  have hhGt0 : hGt M ρ r₁ w = 0 := by
    unfold hGt; dsimp [r₁, I]
    have : (w - (w - I / (M.A w) ^ (M.n - 1))) * (M.A w) ^ (M.n - 1) = I := by
      have : w - (w - I / (M.A w) ^ (M.n - 1)) = I / (M.A w) ^ (M.n - 1) := by ring
      rw [this, div_mul_cancel₀ _ hAw_pos.ne']
    linarith
  have hw_eq : w = cutoffGt M ρ r₁ :=
    cutoffGt_unique M ρ r₁ hρr1 hr11 ⟨max_le hr1w.le haw.le, hw_hi.le⟩ hhGt0
  have hSR : IsSR M (unilateralProfile M (SPA r₁ hr10 hr11) ρ hρ0 hρ1.le) (cutoffGtVisit M w) := by
    have h1 := prop1_cutoffGt_isSR M ρ r₁ hρ0 hρr1 hr11
    rw [← hw_eq] at h1
    exact h1
  refine ⟨r₁, hr10, hr11, hρr1, hr1w, hSR, ?_⟩
  let C := unilateralContinuation_of_isSR M ρ hρ0 hρ1 (SPA r₁ hr10 hr11) (cutoffGtVisit M w) hSR
  have hvh : C.v_hat = C.v_bar :=
    int_v_hat_eq_v_bar_of_rho_le_r M ρ hρ0 hρ1 (SPA r₁ hr10 hr11) (cutoffGtVisit M w) hSR hρr1.le
  have hvbar : C.v_bar = max ρ M.a := by
    show max (min r₁ ρ) M.a = max ρ M.a; rw [min_eq_right hρr1.le]
  have hell : C.ell = 0 := (C.lemmaB1_indifferent hvh).1
  have hF1 : ∀ v ≤ 1, C.F1 v = M.A (max v w) := fun v hv =>
    effDist_cutoffGtVisit_zero M hw_hi.le hv
  have hFriv : ∀ v ∈ Icc ρ 1, C.F_riv v = if v ≤ w then FrivGt M w v else M.A v := fun v hv => by
    have hsym := C.hriv_symm (rivalIdx M) (rivalIdx_ne_zero M) v hv
    rw [← hsym]
    exact effDist_cutoffGtVisit_rival M hw_hi.le hv.2 (rivalIdx_ne_zero M)
  have ht0_eq : C.t0 = t0 := by
    show 1 - C.F1 C.v_bar = t0
    rw [hvbar, hF1 (max ρ M.a) (max_le hρ1.le M.ha1.le), max_eq_right hw_lo.le]
    unfold Market.A; dsimp [t0]; ring
  have hq0_eq : C.q0 = q0 := by
    show 1 - C.F_riv C.v_hat = q0
    rw [hvh, hvbar, hFriv (max ρ M.a) ⟨le_max_left _ _, max_le hρ1.le M.ha1.le⟩]
    simp only [hw_lo.le, ↓reduceIte]
    dsimp [q0, t0]; unfold FrivGt Market.A qRhoM
    have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
    have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
    field_simp [hm, hm1]; ring
  have ht_eq : ∀ q ∈ Icc (0 : ℝ) C.q0, C.t q = reserveIncreasePath t0 q := by
    intro q hq
    have hspec := C.vOfQ_spec hq
    set v := C.vOfQ q
    have hv_ρ : ρ ≤ v := C.hρ_le_vhat.trans hspec.1.1
    have hqv : 1 - C.F_riv v = q := hspec.2
    rw [hFriv v ⟨hv_ρ, hspec.1.2⟩] at hqv
    show 1 - C.F1 v = min q t0
    rw [hF1 v hspec.1.2]
    rcases le_or_gt v w with hvw | hwv
    · simp only [hvw, ↓reduceIte] at hqv
      rw [max_eq_right hvw]
      have ht0_le_q : t0 ≤ q := by
        rw [← hqv]; unfold FrivGt Market.A; dsimp [t0]
        have hF := M.F_monotoneOn_Iic hspec.1.2 hw_hi.le hvw
        have : 0 ≤ (M.F w - M.F v) / ((M.m : ℝ) - 1) := div_nonneg (by linarith) M.m_sub_one_pos_real.le
        linarith
      rw [min_eq_right ht0_le_q]; unfold Market.A; dsimp [t0]; ring
    · simp only [not_le.mpr hwv, ↓reduceIte] at hqv
      rw [max_eq_left hwv.le]
      have hq_le_t0 : q ≤ t0 := by
        rw [← hqv]; unfold Market.A; dsimp [t0]
        have hF := M.F_monotoneOn_Iic hw_hi.le hspec.1.2 hwv.le
        have hdiv : (1 - M.F v) / (M.m : ℝ) ≤ (1 - M.F w) / (M.m : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) M.m_pos_real.le
        linarith
      rw [min_eq_left hq_le_t0]; linarith
  have hrev := C.prop3_quantity_path_rev P
  change sellerRev M (SPA r₁ hr10 hr11) (cutoffGtVisit M w) 0 = pathRev M P.P ρ C.q0 C.t0 C.ell C.t at hrev
  rw [hrev]
  unfold pathRev
  rw [hq0_eq, ht0_eq, hell]
  congr 1; congr 1
  apply intervalIntegral.integral_congr
  intro q hq
  have hq0_nn : 0 ≤ q0 := by rw [← hq0_eq]; exact C.q0_mem_Icc.1
  rw [uIcc_of_le hq0_nn] at hq
  dsimp only
  rw [ht_eq q (by rwa [hq0_eq])]

/-- Per-`n` integral lower bound step for `epsHier_eventually_ge_pow` (kept separate to minimize
elaboration heartbeats). -/
private lemma epsHier_ge_pow_step (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    {n : ℕ} (hn : 2 ≤ n) {ρ_val t0 δ c₀ : ℝ}
    (hρ0 : 0 ≤ ρ_val) (hρ1 : ρ_val < 1) (ht0_pos : 0 < t0) (hδ_pos : 0 < δ)
    (hc₀_pos : 0 < c₀) (ht0δ_lt : t0 + δ < 1 / (M.m : ℝ))
    (hmt0_oo : (M.m : ℝ) * t0 ∈ Ioo (0 : ℝ) 1)
    (hρw : ρ_val < P.P ((M.m : ℝ) * t0))
    (ht0δ_qρ : t0 + δ < qRhoM M ρ_val)
    (hg_ge : ∀ q ∈ Icc t0 (t0 + δ),
      (c₀ / 2) * (q - t0) ≤ M.cournotRev P.P t0 q - M.cournotRev P.P q q)
    (herr : (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) *
      ((1 - (t0 + δ)) / (1 - t0)) ^ (n - 1) / (1 - t0) < c₀ / 4) :
    (c₀ / 4) * (1 - t0) ^ n ≤ epsHier (M.withBuyers n hn) ρ_val hρ0 hρ1 := by
  let Mn := M.withBuyers n hn
  let Pn := P.withBuyers n hn
  have hm_pos : (0 : ℝ) < M.m := M.m_pos_real
  have hm2 : (2 : ℝ) ≤ (M.m : ℝ) := by exact_mod_cast M.hm
  set w := P.P ((M.m : ℝ) * t0)
  have hw_lt1 : w < 1 := by
    rw [← P.hP_zero]
    exact P.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hmt0_oo) hmt0_oo.1
  have hw_lo : max ρ_val Mn.a < w := by rw [show Mn.a = 0 from ha, max_eq_left hρ0]; exact hρw
  have ht0_F : (1 - Mn.F w) / (Mn.m : ℝ) = t0 := by
    show (1 - M.F (P.P ((M.m : ℝ) * t0))) / (M.m : ℝ) = t0
    rw [P.hP_right _ (Ioo_subset_Icc_self hmt0_oo)]; field_simp [hm_pos.ne']; ring
  obtain ⟨r₁, hr10, hr11, _, _, hSR, hrev⟩ :=
    reserve_increase_realization Mn Pn hρ0 hρ1 hw_lo hw_lt1
  rw [ht0_F] at hrev
  set q_ρ := qRhoM M ρ_val
  set q0 := ((M.m : ℝ) * q_ρ - t0) / ((M.m : ℝ) - 1)
  have hq_ρ_lt : t0 < q_ρ := by linarith
  have hq_ρ_lt_q0 : q_ρ < q0 := by
    dsimp [q0]; rw [lt_div_iff₀ M.m_sub_one_pos_real]; linarith
  have hq0_le1 : q0 ≤ 1 := by
    dsimp [q0]; rw [div_le_one M.m_sub_one_pos_real]
    have hq_le := qRhoM_le_inv_m M hρ1.le
    have hmq : (M.m : ℝ) * q_ρ ≤ 1 := by rwa [le_div_iff₀ hm_pos, mul_comm] at hq_le
    linarith [hm2]
  have hgain_le_eps :
      pathRev Mn Pn.P ρ_val q0 t0 0 (reserveIncreasePath t0) -
        pathRev Mn Pn.P ρ_val q_ρ q_ρ 0 id ≤ epsHier Mn ρ_val hρ0 hρ1 := by
    have hbase := int_sellerRev_symmetric_SPA Mn Pn ρ_val hρ0 hρ1
    have hmem : pathRev Mn Pn.P ρ_val q0 t0 0 (reserveIncreasePath t0) -
        pathRev Mn Pn.P ρ_val q_ρ q_ρ 0 id ∈
        {g : ℝ | ∃ (mech : HierarchicalMech) (θ : VisitStrategy Mn),
          IsSR Mn (unilateralProfile Mn mech ρ_val hρ0 hρ1.le) θ ∧
          g = sellerRev Mn mech θ 0 - sellerRev Mn (SPA ρ_val hρ0 hρ1.le) (uniformVisit Mn) 0} :=
      ⟨SPA r₁ hr10 hr11, cutoffGtVisit Mn w, hSR, by rw [hrev, hbase]; rfl⟩
    have hsub : {g : ℝ | ∃ (mech : HierarchicalMech) (θ : VisitStrategy Mn),
        IsSR Mn (unilateralProfile Mn mech ρ_val hρ0 hρ1.le) θ ∧
        g = sellerRev Mn mech θ 0 - sellerRev Mn (SPA ρ_val hρ0 hρ1.le) (uniformVisit Mn) 0} ⊆
        {g : ℝ | ∃ D : BICDeviation Mn ρ_val,
          g = pathRev Mn Pn.P ρ_val D.q0 D.t0 D.ell D.t -
              pathRev Mn Pn.P ρ_val (qRhoM Mn ρ_val) (qRhoM Mn ρ_val) 0 id} := by
      rintro g ⟨mech, θ, hSR', rfl⟩
      exact ⟨bicDeviation_of_isSR Mn ρ_val hρ0 hρ1 mech θ hSR', by
        rw [bicDeviation_of_isSR_rev Mn Pn ρ_val hρ0 hρ1 mech θ hSR',
            int_sellerRev_symmetric_SPA Mn Pn ρ_val hρ0 hρ1]; rfl⟩
    exact le_csSup ((epsBIC_bddAbove Mn Pn hρ0 hρ1).mono hsub) hmem
  have hcr : ∀ a b, Mn.cournotRev Pn.P a b = M.cournotRev P.P a b := fun _ _ => rfl
  let g : ℝ → ℝ := fun q => M.cournotRev P.P t0 q - M.cournotRev P.P q q
  have htS_mono : MonotoneOn (reserveIncreasePath t0) (Icc 0 q0) :=
    fun _ _ _ _ h => min_le_min_right t0 h
  have htS_dom : ∀ q ∈ Icc (0 : ℝ) q0,
      reserveIncreasePath t0 q + ((Mn.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
    intro q hq; unfold reserveIncreasePath
    have hq_le := qRhoM_le_inv_m M hρ1.le
    have hmq : (M.m : ℝ) * q_ρ ≤ 1 := by rwa [le_div_iff₀ hm_pos, mul_comm] at hq_le
    have hq0_eq : t0 + ((M.m : ℝ) - 1) * q0 = (M.m : ℝ) * q_ρ := by
      dsimp [q0]; field_simp [M.m_sub_one_pos_real.ne']; ring
    exact ⟨add_nonneg (le_min hq.1 ht0_pos.le) (mul_nonneg M.m_sub_one_pos_real.le hq.1), by
      have : min q t0 ≤ t0 := min_le_right _ _
      change min q t0 + ((M.m : ℝ) - 1) * q ≤ 1
      nlinarith [hq.2, M.m_sub_one_pos_real]⟩
  have hint_tS := monotoneOn_cournot_integrable Mn (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))
    Pn htS_mono htS_dom
  have hint_id := monotoneOn_cournot_integrable Mn (ht0_pos.le.trans hq_ρ_lt.le) Pn
    (fun _ _ _ _ h => h) fun q hq => by
      have harg : q + ((Mn.m : ℝ) - 1) * q = (Mn.m : ℝ) * q := by ring
      rw [harg]
      exact ⟨mul_nonneg hm_pos.le hq.1, by
        have := hq.2.trans (qRhoM_le_inv_m M hρ1.le); rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
  have hsp_tS1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_tS.mono_set (by rw [uIcc_of_le ht0_pos.le, uIcc_of_le (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))]
                          exact Icc_subset_Icc_right (hq_ρ_lt.le.trans hq_ρ_lt_q0.le)))
    (hint_tS.mono_set (by rw [uIcc_of_le hq_ρ_lt.le, uIcc_of_le (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))]
                          exact Icc_subset_Icc ht0_pos.le hq_ρ_lt_q0.le))
  have hsp_tS2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_tS.mono_set (by rw [uIcc_of_le (ht0_pos.le.trans hq_ρ_lt.le), uIcc_of_le (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))]
                          exact Icc_subset_Icc_right hq_ρ_lt_q0.le))
    (hint_tS.mono_set (by rw [uIcc_of_le hq_ρ_lt_q0.le, uIcc_of_le (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))]
                          exact Icc_subset_Icc_left (ht0_pos.le.trans hq_ρ_lt.le)))
  have hsp_id := intervalIntegral.integral_add_adjacent_intervals
    (hint_id.mono_set (by rw [uIcc_of_le ht0_pos.le, uIcc_of_le (ht0_pos.le.trans hq_ρ_lt.le)]
                          exact Icc_subset_Icc_right hq_ρ_lt.le))
    (hint_id.mono_set (by rw [uIcc_of_le hq_ρ_lt.le, uIcc_of_le (ht0_pos.le.trans hq_ρ_lt.le)]
                          exact Icc_subset_Icc_left ht0_pos.le))
  have hcancel0 : ∫ q in (0 : ℝ)..t0, Mn.cournotRev Pn.P (reserveIncreasePath t0 q) q * Mn.W q =
      ∫ q in (0 : ℝ)..t0, Mn.cournotRev Pn.P q q * Mn.W q := by
    apply intervalIntegral.integral_congr; intro q hq; rw [uIcc_of_le ht0_pos.le] at hq
    simp [reserveIncreasePath, min_eq_left hq.2]
  have htop_nn : 0 ≤ ∫ q in q_ρ..q0, Mn.cournotRev Pn.P (reserveIncreasePath t0 q) q * Mn.W q := by
    apply intervalIntegral.integral_nonneg hq_ρ_lt_q0.le
    intro q hq
    have hq_mem : q ∈ Icc (0 : ℝ) q0 := ⟨(ht0_pos.le.trans hq_ρ_lt.le).trans hq.1, hq.2⟩
    have hP := Pn.hP_mem _ (htS_dom q hq_mem)
    exact mul_nonneg (mul_nonneg (le_min hq_mem.1 ht0_pos.le) (Mn.ha0.trans hP.1))
      (cm_W_nonneg Mn (hq.2.trans hq0_le1))
  have hmid_int : IntervalIntegrable (fun q => g q * Mn.W q) volume t0 q_ρ := by
    have h1 := hint_tS.mono_set (by
      rw [uIcc_of_le hq_ρ_lt.le, uIcc_of_le (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))]
      exact Icc_subset_Icc ht0_pos.le hq_ρ_lt_q0.le)
    have h2 := hint_id.mono_set (by
      rw [uIcc_of_le hq_ρ_lt.le, uIcc_of_le (ht0_pos.le.trans hq_ρ_lt.le)]
      exact Icc_subset_Icc_left ht0_pos.le)
    refine (h1.sub h2).congr fun q hq => ?_
    rw [uIoc_of_le hq_ρ_lt.le] at hq
    dsimp only [g, reserveIncreasePath]
    rw [min_eq_right hq.1.le, hcr, hcr]; ring
  have hdiff_mid : (∫ q in t0..q_ρ, Mn.cournotRev Pn.P (reserveIncreasePath t0 q) q * Mn.W q) -
      (∫ q in t0..q_ρ, Mn.cournotRev Pn.P q q * Mn.W q) = ∫ q in t0..q_ρ, g q * Mn.W q := by
    rw [← intervalIntegral.integral_sub
        (hint_tS.mono_set (by rw [uIcc_of_le hq_ρ_lt.le, uIcc_of_le (ht0_pos.le.trans (hq_ρ_lt.le.trans hq_ρ_lt_q0.le))]
                              exact Icc_subset_Icc ht0_pos.le hq_ρ_lt_q0.le))
        (hint_id.mono_set (by rw [uIcc_of_le hq_ρ_lt.le, uIcc_of_le (ht0_pos.le.trans hq_ρ_lt.le)]
                              exact Icc_subset_Icc_left ht0_pos.le))]
    apply intervalIntegral.integral_congr; intro q hq; rw [uIcc_of_le hq_ρ_lt.le] at hq
    dsimp only [g, reserveIncreasePath]
    rw [min_eq_right hq.1, hcr, hcr]; ring
  have hsp_g := intervalIntegral.integral_add_adjacent_intervals
    (hmid_int.mono_set (by rw [uIcc_of_le (by linarith : t0 ≤ t0 + δ), uIcc_of_le hq_ρ_lt.le]
                           exact Icc_subset_Icc_right ht0δ_qρ.le))
    (hmid_int.mono_set (by rw [uIcc_of_le ht0δ_qρ.le, uIcc_of_le hq_ρ_lt.le]
                           exact Icc_subset_Icc_left (by linarith)))
  have hg_part1 : (c₀ / 2) * ((1 - t0) ^ n - (1 - (t0 + δ)) ^ n - (n : ℝ) * δ * (1 - (t0 + δ)) ^ (n - 1)) ≤
      ∫ q in t0..(t0 + δ), g q * Mn.W q := by
    have hev_lin : ∫ q in t0..(t0 + δ), (c₀ / 2) * ((q - t0) * Mn.W q) =
        (c₀ / 2) * ((1 - t0) ^ n - (1 - (t0 + δ)) ^ n - (n : ℝ) * δ * (1 - (t0 + δ)) ^ (n - 1)) := by
      rw [intervalIntegral.integral_const_mul, integral_q_sub_mul_W Mn t0 (t0 + δ)]
      have : t0 + δ - t0 = δ := by ring
      rw [this]; rfl
    rw [← hev_lin]
    apply intervalIntegral.integral_mono_on (by linarith)
      ((((continuous_id.sub continuous_const).mul (cm_W_continuous Mn)).const_mul (c₀ / 2)).intervalIntegrable _ _)
      (hmid_int.mono_set (by rw [uIcc_of_le (by linarith : t0 ≤ t0 + δ), uIcc_of_le hq_ρ_lt.le]
                             exact Icc_subset_Icc_right ht0δ_qρ.le))
    intro q hq
    have hW := cm_W_nonneg Mn (hq.2.trans (ht0δ_lt.le.trans (inv_m_le_one M)))
    calc (c₀ / 2) * ((q - t0) * Mn.W q) = ((c₀ / 2) * (q - t0)) * Mn.W q := by ring
      _ ≤ g q * Mn.W q := mul_le_mul_of_nonneg_right (hg_ge q hq) hW
  have hg_part2 : -((n : ℝ) * (1 - (t0 + δ)) ^ (n - 1)) ≤ ∫ q in (t0 + δ)..q_ρ, g q * Mn.W q := by
    have h1 : ∫ q in (t0 + δ)..q_ρ, (-Mn.W q) ≤ ∫ q in (t0 + δ)..q_ρ, g q * Mn.W q := by
      apply intervalIntegral.integral_mono_on ht0δ_qρ.le
        ((cm_W_continuous Mn).neg.intervalIntegrable _ _)
        (hmid_int.mono_set (by rw [uIcc_of_le ht0δ_qρ.le, uIcc_of_le hq_ρ_lt.le]
                               exact Icc_subset_Icc_left (by linarith)))
      intro q hq
      have hq_mem : q ∈ Icc (0 : ℝ) q0 := ⟨(ht0_pos.le.trans (by linarith)).trans hq.1, hq.2.trans hq_ρ_lt_q0.le⟩
      have hq_id_dom : q + ((Mn.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
        have harg : q + ((Mn.m : ℝ) - 1) * q = (Mn.m : ℝ) * q := by ring
        rw [harg]
        exact ⟨mul_nonneg hm_pos.le hq_mem.1, by
          have := hq.2.trans (qRhoM_le_inv_m M hρ1.le); rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
      have hP1 := Pn.hP_mem _ (by
        have := htS_dom q hq_mem; unfold reserveIncreasePath at this
        rwa [min_eq_right (by linarith [hq.1])] at this)
      have hP2 := Pn.hP_mem _ hq_id_dom
      have hPi1_nn : 0 ≤ M.cournotRev P.P t0 q := mul_nonneg ht0_pos.le (M.ha0.trans hP1.1)
      have hPi2_le : M.cournotRev P.P q q ≤ 1 := by
        unfold Market.cournotRev
        calc q * P.P (q + ((M.m : ℝ) - 1) * q) ≤ 1 * 1 :=
              mul_le_mul (hq.2.trans (qRhoM_le_one M hρ1.le)) hP2.2 (M.ha0.trans hP2.1) zero_le_one
          _ = 1 := one_mul 1
      have hg_ge_neg1 : -1 ≤ g q := by dsimp [g]; linarith
      have hW := cm_W_nonneg Mn (hq.2.trans (qRhoM_le_one M hρ1.le))
      change -(Mn.W q) ≤ g q * Mn.W q
      nlinarith
    rw [intervalIntegral.integral_neg, integral_W_eq Mn] at h1
    change -((n : ℝ) * ((1 - (t0 + δ)) ^ (n - 1) - (1 - q_ρ) ^ (n - 1))) ≤ _ at h1
    have hnn : 0 ≤ (1 - q_ρ) ^ (n - 1) := pow_nonneg (by linarith [qRhoM_le_one M hρ1.le]) _
    nlinarith [Mn.n_pos_real]
  have hbd_base : (n : ℝ) * ρ_val * q_ρ * (1 - q_ρ) ^ (n - 1) ≤ (n : ℝ) * (1 - (t0 + δ)) ^ (n - 1) := by
    have hpow : (1 - q_ρ) ^ (n - 1) ≤ (1 - (t0 + δ)) ^ (n - 1) :=
      pow_le_pow_left₀ (by linarith [qRhoM_le_one M hρ1.le]) (by linarith) _
    have hρq : ρ_val * q_ρ ≤ 1 := by
      calc ρ_val * q_ρ ≤ 1 * 1 := mul_le_mul hρ1.le (qRhoM_le_one M hρ1.le)
            (qRhoM_pos M hρ1).le zero_le_one
        _ = 1 := one_mul 1
    calc (n : ℝ) * ρ_val * q_ρ * (1 - q_ρ) ^ (n - 1)
        = (n : ℝ) * (ρ_val * q_ρ) * (1 - q_ρ) ^ (n - 1) := by ring
      _ ≤ (n : ℝ) * 1 * (1 - (t0 + δ)) ^ (n - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hρq Mn.n_pos_real.le) hpow
            (pow_nonneg (by linarith [qRhoM_le_one M hρ1.le]) _) (mul_nonneg Mn.n_pos_real.le zero_le_one)
      _ = (n : ℝ) * (1 - (t0 + δ)) ^ (n - 1) := by ring
  have hbd_dev_nn : 0 ≤ (n : ℝ) * ρ_val * t0 * (1 - q0) ^ (n - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg Mn.n_pos_real.le hρ0) ht0_pos.le)
      (pow_nonneg (by linarith) _)
  have h1t0_pos : 0 < 1 - t0 := by linarith [ht0δ_lt, inv_m_le_one M]
  have h1t0δ_nn : 0 ≤ 1 - (t0 + δ) := by linarith [ht0δ_lt, inv_m_le_one M]
  have hpow_n_le : (1 - (t0 + δ)) ^ n ≤ (1 - (t0 + δ)) ^ (n - 1) := by
    have hsucc : n = (n - 1) + 1 := by omega
    calc (1 - (t0 + δ)) ^ n = (1 - (t0 + δ)) ^ ((n - 1) + 1) := congrArg ((1 - (t0 + δ)) ^ ·) hsucc
      _ = (1 - (t0 + δ)) ^ (n - 1) * (1 - (t0 + δ)) := pow_succ _ _
      _ ≤ (1 - (t0 + δ)) ^ (n - 1) := mul_le_of_le_one_right (pow_nonneg h1t0δ_nn _) (by linarith)
  have herr_scaled :
      (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) * (1 - (t0 + δ)) ^ (n - 1) < (c₀ / 4) * (1 - t0) ^ n := by
    have hpow_sp : (1 - t0) ^ n = (1 - t0) * (1 - t0) ^ (n - 1) := by
      have hsucc : n = (n - 1) + 1 := by omega
      calc (1 - t0) ^ n = (1 - t0) ^ ((n - 1) + 1) := congrArg ((1 - t0) ^ ·) hsucc
        _ = (1 - t0) * (1 - t0) ^ (n - 1) := pow_succ' _ _
    have hmul := mul_lt_mul_of_pos_right herr (pow_pos h1t0_pos n)
    rw [div_pow] at hmul
    have hsimp : (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) *
        ((1 - (t0 + δ)) ^ (n - 1) / (1 - t0) ^ (n - 1)) / (1 - t0) * (1 - t0) ^ n =
        (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) * (1 - (t0 + δ)) ^ (n - 1) := by
      rw [hpow_sp]; field_simp [h1t0_pos.ne', (pow_pos h1t0_pos (n - 1)).ne']
    rwa [hsimp] at hmul
  have htotal : (c₀ / 4) * (1 - t0) ^ n ≤
      pathRev Mn Pn.P ρ_val q0 t0 0 (reserveIncreasePath t0) -
        pathRev Mn Pn.P ρ_val q_ρ q_ρ 0 id := by
    unfold pathRev; simp only [sub_zero, id_eq]
    have hMn_cast : (Mn.n : ℝ) = (n : ℝ) := rfl
    have hMn_sub : Mn.n - 1 = n - 1 := rfl
    rw [hMn_cast, hMn_sub]
    have h1 : (c₀ / 2) * (1 - t0) ^ n - (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) * (1 - (t0 + δ)) ^ (n - 1) ≤
        ((n : ℝ) * ρ_val * t0 * (1 - q0) ^ (n - 1) +
          ∫ q in (0 : ℝ)..q0, Mn.cournotRev Pn.P (reserveIncreasePath t0 q) q * Mn.W q) -
        ((n : ℝ) * ρ_val * q_ρ * (1 - q_ρ) ^ (n - 1) +
          ∫ q in (0 : ℝ)..q_ρ, Mn.cournotRev Pn.P q q * Mn.W q) := by
      have hterm1 : (c₀ / 2) * (1 - (t0 + δ)) ^ n ≤ (c₀ / 2) * (1 - (t0 + δ)) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hpow_n_le (by positivity)
      linarith [hsp_tS1, hsp_tS2, hsp_id, hcancel0, htop_nn, hdiff_mid, hsp_g,
                hg_part1, hg_part2, hbd_base, hbd_dev_nn, hterm1]
    linarith
  exact htotal.trans hgain_le_eps

/-- Matching large-`n` lower bound for any fixed `t0 ∈ (q*, 1/m)` along any `ρ_n → 0`:
eventually `epsHier ≥ (c / 4) * (1 - t0)^n` where `c = -ψ_m(P(m * t0)) > 0`. -/
private lemma epsHier_eventually_ge_pow (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1))
    {ρ : ℕ → ℝ} (hρ_mem : ∀ n, ρ n ∈ Ico (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 0))
    {t0 : ℝ} (ht0 : t0 ∈ Ioo (qStarM M) (1 / (M.m : ℝ))) :
    ∃ c > 0, ∀ᶠ n in atTop, ∀ (hn : 2 ≤ n),
      c * (1 - t0) ^ n ≤ epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2 := by
  have hm_pos : (0 : ℝ) < M.m := M.m_pos_real
  have ht0_pos : 0 < t0 := (qStarM_spec M P ha hpsi_mono).1.1.trans ht0.1
  have hmt0_oo : (M.m : ℝ) * t0 ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hm_pos ht0_pos, by have := ht0.2; rwa [lt_div_iff₀ hm_pos, mul_comm] at this⟩
  set w := P.P ((M.m : ℝ) * t0)
  have hw_oo : w ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · rw [← ha, ← P.hP_one]
      exact P.hP_strictAnti (Ioo_subset_Icc_self hmt0_oo) (right_mem_Icc.mpr zero_le_one) hmt0_oo.2
    · rw [← P.hP_zero]
      exact P.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hmt0_oo) hmt0_oo.1
  have hpsi_neg : M.psi w < 0 := (qStarM_spec M P ha hpsi_mono).2.2.2.2.2 t0 ⟨ht0.1, ht0.2.le⟩
  set c₀ := -M.psi w
  have hc₀_pos : 0 < c₀ := by linarith
  let g : ℝ → ℝ := fun q => M.cournotRev P.P t0 q - M.cournotRev P.P q q
  have hg_t0 : g t0 = 0 := by dsimp [g]; ring
  have hg_deriv : HasDerivAt g c₀ t0 := by
    have h1 : HasDerivAt (fun q => t0 + ((M.m : ℝ) - 1) * q) ((M.m : ℝ) - 1) t0 := by
      have h := ((hasDerivAt_id t0).const_mul ((M.m : ℝ) - 1)).const_add t0
      simpa only [mul_one, id_eq] using h
    have hP1 : HasDerivAt (fun q => P.P (t0 + ((M.m : ℝ) - 1) * q))
        ((-1 / M.f w) * ((M.m : ℝ) - 1)) t0 := by
      have harg : t0 + ((M.m : ℝ) - 1) * t0 = (M.m : ℝ) * t0 := by ring
      have h0 := P.hP_deriv_open ((M.m : ℝ) * t0) hmt0_oo
      rw [← harg] at h0
      have h := h0.comp t0 h1
      simpa only [Function.comp_def, harg] using h
    have hd1 : HasDerivAt (fun q => M.cournotRev P.P t0 q) (t0 * ((-1 / M.f w) * ((M.m : ℝ) - 1))) t0 :=
      hP1.const_mul t0
    have h2 : HasDerivAt (fun q => q + ((M.m : ℝ) - 1) * q) (M.m : ℝ) t0 := by
      have heq : (fun q : ℝ => q + ((M.m : ℝ) - 1) * q) = fun q => (M.m : ℝ) * q := by ext q; ring
      rw [heq]; simpa using (hasDerivAt_id t0).const_mul (M.m : ℝ)
    have hP2 : HasDerivAt (fun q => P.P (q + ((M.m : ℝ) - 1) * q)) ((-1 / M.f w) * (M.m : ℝ)) t0 := by
      have harg : t0 + ((M.m : ℝ) - 1) * t0 = (M.m : ℝ) * t0 := by ring
      have h0 := P.hP_deriv_open ((M.m : ℝ) * t0) hmt0_oo
      rw [← harg] at h0
      have h := h0.comp t0 h2
      simpa only [Function.comp_def, harg] using h
    have hd2 : HasDerivAt (fun q => M.cournotRev P.P q q)
        (1 * w + t0 * ((-1 / M.f w) * (M.m : ℝ))) t0 := by
      have harg : t0 + ((M.m : ℝ) - 1) * t0 = (M.m : ℝ) * t0 := by ring
      have hmul : HasDerivAt (fun q => q * P.P (q + ((M.m : ℝ) - 1) * q))
          (1 * P.P (t0 + ((M.m : ℝ) - 1) * t0) + t0 * ((-1 / M.f w) * (M.m : ℝ))) t0 :=
        (hasDerivAt_id t0).mul hP2
      rw [harg] at hmul
      exact hmul
    have hsub := hd1.sub hd2
    have hdeq : t0 * (-1 / M.f w * ((M.m : ℝ) - 1)) - (1 * w + t0 * (-1 / M.f w * (M.m : ℝ))) = c₀ := by
      dsimp [c₀, w]
      have hMR := MR_eq M P (Ioo_subset_Icc_self hmt0_oo)
      unfold MR at hMR
      have hf_ne : M.f (P.P ((M.m : ℝ) * t0)) ≠ 0 := (M.hf_pos _ (P.hP_mem _ (Ioo_subset_Icc_self hmt0_oo))).ne'
      rw [hMR]; field_simp [hm_pos.ne', hf_ne]; ring
    rwa [hdeq] at hsub
  have hslope_lim := hasDerivAt_iff_tendsto_slope.mp hg_deriv
  have hev_slope : ∀ᶠ q in 𝓝[≠] t0, c₀ / 2 < slope g t0 q :=
    hslope_lim.eventually (Ioi_mem_nhds (half_lt_self hc₀_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_slope
  obtain ⟨δ₀, hδ₀, hδ₀_spec⟩ := hev_slope
  set δ := min (δ₀ / 2) ((1 / (M.m : ℝ) - t0) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos (sub_pos.mpr ht0.2))
  have ht0δ_lt : t0 + δ < 1 / (M.m : ℝ) := by
    have : δ ≤ (1 / (M.m : ℝ) - t0) / 2 := min_le_right _ _; linarith
  have hg_ge : ∀ q ∈ Icc t0 (t0 + δ), (c₀ / 2) * (q - t0) ≤ g q := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | hlt
    · rw [hg_t0, sub_self, mul_zero]
    have hdist : dist q t0 < δ₀ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
      have h1 : q - t0 ≤ δ := by linarith [hq.2]
      have h2 : δ ≤ δ₀ / 2 := min_le_left _ _
      linarith
    have hs := hδ₀_spec hdist hlt.ne'
    rw [slope_def_field, hg_t0, sub_zero, lt_div_iff₀ (sub_pos.mpr hlt)] at hs
    linarith
  have hqρ_lim : Tendsto (fun n => qRhoM M (ρ n)) atTop (𝓝 (1 / (M.m : ℝ))) := by
    have hF_lim : Tendsto (fun n => M.F (ρ n)) atTop (𝓝 0) := by
      have hc : ContinuousWithinAt M.F (Icc 0 1) 0 := by
        rw [← ha]; exact M.F_continuousOn M.a (left_mem_Icc.mpr M.ha1.le)
      have h0 : M.F 0 = 0 := by simpa [ha] using M.hF_a
      rw [← h0]
      exact hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hρ_lim
        (Eventually.of_forall fun n => Ico_subset_Icc_self (hρ_mem n)))
    have h1 : Tendsto (fun n => (1 - M.F (ρ n)) / (M.m : ℝ)) atTop (𝓝 ((1 - 0) / (M.m : ℝ))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hF_lim).div_const (M.m : ℝ)
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_; unfold qRhoM; rw [ha, max_eq_left (hρ_mem n).1]
  have h1t0_pos : 0 < 1 - t0 := by linarith [ht0.2, inv_m_le_one M]
  have h1t0δ_nn : 0 ≤ 1 - (t0 + δ) := by linarith [ht0δ_lt, inv_m_le_one M]
  have hratio_lt1 : (1 - (t0 + δ)) / (1 - t0) < 1 := by
    rw [div_lt_one h1t0_pos]; linarith
  have hratio_nn : 0 ≤ (1 - (t0 + δ)) / (1 - t0) := div_nonneg h1t0δ_nn h1t0_pos.le
  have hdecay : Tendsto (fun n : ℕ =>
      (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) * ((1 - (t0 + δ)) / (1 - t0)) ^ (n - 1) / (1 - t0))
      atTop (𝓝 0) := by
    have hr_pow : Tendsto (fun n : ℕ => ((1 - (t0 + δ)) / (1 - t0)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt1
    have hnr_pow : Tendsto (fun n : ℕ => (n : ℝ) * ((1 - (t0 + δ)) / (1 - t0)) ^ n) atTop (𝓝 0) := by
      have h := tendsto_self_mul_const_pow_of_abs_lt_one (r := (1 - (t0 + δ)) / (1 - t0))
        (by rw [abs_of_nonneg hratio_nn]; exact hratio_lt1)
      simpa using h
    have hsub1 : Tendsto (fun n : ℕ => n - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩
    have hr_s : Tendsto (fun n : ℕ => ((1 - (t0 + δ)) / (1 - t0)) ^ (n - 1)) atTop (𝓝 0) :=
      hr_pow.comp hsub1
    have hnr_s : Tendsto (fun n : ℕ => (n : ℝ) * ((1 - (t0 + δ)) / (1 - t0)) ^ (n - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) * ((1 - (t0 + δ)) / (1 - t0)) ^ (n - 1))
          atTop (𝓝 0) := hnr_pow.comp hsub1
      have h2 := h1.add hr_s
      rw [add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Nat.cast_sub hn, Nat.cast_one]; ring
    have hcomb := ((hr_s.const_mul (c₀ / 2)).add (hnr_s.const_mul (c₀ / 2 * δ + 2))).div_const (1 - t0)
    rw [mul_zero, mul_zero, add_zero, zero_div] at hcomb
    refine hcomb.congr fun n => ?_; ring
  have hev1 : ∀ᶠ n in atTop, ρ n < w := hρ_lim.eventually (Iio_mem_nhds hw_oo.1)
  have hev2 : ∀ᶠ n in atTop, t0 + δ < qRhoM M (ρ n) := hqρ_lim.eventually (Ioi_mem_nhds ht0δ_lt)
  have hev3 : ∀ᶠ n : ℕ in atTop,
      (c₀ / 2 + (c₀ / 2 * δ + 2) * (n : ℝ)) * ((1 - (t0 + δ)) / (1 - t0)) ^ (n - 1) / (1 - t0) < c₀ / 4 :=
    hdecay.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c₀ / 4))
  refine ⟨c₀ / 4, by positivity, ?_⟩
  filter_upwards [hev1, hev2, hev3] with n hρw ht0δ_qρ herr hn
  exact epsHier_ge_pow_step M P ha hn (hρ_mem n).1 (hρ_mem n).2 ht0_pos hδ_pos hc₀_pos
    ht0δ_lt hmt0_oo hρw ht0δ_qρ hg_ge herr

/-- **Theorem S5.2 / Main-Paper Theorem 7(i) (`thm_eps_zero_rate`)**:
For any fixed `m ≥ 2`, uncovered market `a = 0`, nondecreasing `ψ_m` on `[0, 1]` with unique
root `vStar M`, and ANY sequence `ρ_n ∈ [0, 1)` with `ρ_n → 0`:
`lim_{n → ∞} (1 / n) * log (ε_n(ρ_n)) = lim_{n → ∞} (1 / n) * log (ε_n^BIC(ρ_n)) = log (A(v_m*)) < 0`. -/
theorem thm_eps_zero_rate (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1))
    (hunique : ∀ v ∈ Icc (0 : ℝ) 1, M.psi v = 0 → v = vStar M)
    {ρ : ℕ → ℝ} (hρ_mem : ∀ n, ρ n ∈ Ico (0 : ℝ) 1) (hρ_lim : Tendsto ρ atTop (𝓝 0)) :
    Real.log (M.A (vStar M)) < 0 ∧
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2)
      else 0) atTop (𝓝 (Real.log (M.A (vStar M)))) ∧
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n))
      else 0) atTop (𝓝 (Real.log (M.A (vStar M)))) := by
  obtain ⟨hq_ioo, h1q, hA_ioo, _, _, _⟩ := qStarM_spec M P ha hpsi_mono
  have hlog_neg : Real.log (M.A (vStar M)) < 0 := Real.log_neg hA_ioo.1 hA_ioo.2
  have hlog_n_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, add_zero, one_mul] at h
    exact h.comp tendsto_natCast_atTop_atTop
  have hqsr_lim : Tendsto (fun n => qStarRho M P (ρ n)) atTop (𝓝 (qStarM M)) :=
    qStarRho_tendsto_qStarM M P ha hpsi_mono hunique hρ_mem hρ_lim
  -- Upper envelope: `(1/n) * log(n * (1 + ρ_n) * (1 - q_*(ρ_n))^(n - 1)) → log(A(v_m*))`
  have hupper_lim : Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * Real.log ((n : ℝ) * (1 + ρ n) * (1 - qStarRho M P (ρ n)) ^ (n - 1)))
      atTop (𝓝 (Real.log (M.A (vStar M)))) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (1 + ρ n) / (n : ℝ)) atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun n => Real.log (1 + ρ n)) atTop (𝓝 0) := by
        have h1ρ : Tendsto (fun n => 1 + ρ n) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hρ_lim
        have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1ρ
        simpa [Function.comp_def, Real.log_one] using this
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using hlog1.mul hinv
    have h2 : Tendsto (fun n : ℕ => (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * Real.log (1 - qStarRho M P (ρ n)))
        atTop (𝓝 (Real.log (M.A (vStar M)))) := by
      have hfrac : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ))⁻¹) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]
      have hlogq : Tendsto (fun n => Real.log (1 - qStarRho M P (ρ n))) atTop
          (𝓝 (Real.log (M.A (vStar M)))) := by
        rw [← h1q]
        exact (Real.continuousAt_log (by linarith [h1q, hA_ioo.1])).tendsto.comp
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hqsr_lim)
      simpa using hfrac.mul hlogq
    have hsum := (hlog_n_div.add h1).add h2
    rw [zero_add, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
    have h1ρ_pos : 0 < 1 + ρ n := by linarith [(hρ_mem n).1]
    have hq_spec := qStarRho_spec M P ha hpsi_mono (hρ_mem n).1 (hρ_mem n).2
    have h1qs_pos : 0 < 1 - qStarRho M P (ρ n) := by
      linarith [hq_spec.1.2, qRhoM_le_one M (hρ_mem n).2.le]
    rw [Real.log_mul (mul_pos hn_pos h1ρ_pos).ne' (pow_pos h1qs_pos _).ne',
        Real.log_mul hn_pos.ne' h1ρ_pos.ne', Real.log_pow]
    ring
  -- Show both sequences lie in `(log(A(v*)) - ε, log(A(v*)) + ε)` eventually
  have hboth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.log (M.A (vStar M)) - ε <
        (if hn : 2 ≤ n then
          (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2)
        else 0) ∧
      (if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2)
      else 0) ≤
      (if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n))
      else 0) ∧
      (if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n))
      else 0) < Real.log (M.A (vStar M)) + ε := by
    intro ε hε
    -- Pick `t0 ∈ (q*, 1/m)` close to `q*` so `log (1 - t0) > log(A(v*)) - ε / 2`
    have hcont_log : ContinuousAt (fun q => Real.log (1 - q)) (qStarM M) :=
      (Real.continuousAt_log (by linarith [h1q, hA_ioo.1])).comp
        ((continuous_const.sub continuous_id).continuousAt)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_log (ε / 2) (half_pos hε)
    set t0 := qStarM M + min (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2)
    have ht0_ioo : t0 ∈ Ioo (qStarM M) (1 / (M.m : ℝ)) := by
      have hd : 0 < min (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2) :=
        lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hq_ioo.2))
      have hd2 : min (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2) ≤ (1 / (M.m : ℝ) - qStarM M) / 2 :=
        min_le_right _ _
      exact ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
    have hlog_t0 : Real.log (M.A (vStar M)) - ε / 2 < Real.log (1 - t0) := by
      have hdist : dist t0 (qStarM M) < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht0_ioo.1)]
        have : t0 - qStarM M ≤ δ₁ / 2 := by dsimp [t0]; linarith [min_le_left (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2)]
        linarith
      have hb := hball hdist
      rw [Real.dist_eq, h1q, abs_lt] at hb; linarith
    obtain ⟨c, hc_pos, hev_lo⟩ := epsHier_eventually_ge_pow M P ha hpsi_mono hρ_mem hρ_lim ht0_ioo
    have hev_c : ∀ᶠ n : ℕ in atTop, -(ε / 2) < Real.log c / (n : ℝ) := by
      have hlim : Tendsto (fun n : ℕ => Real.log c / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log c)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      exact hlim.eventually (Ioi_mem_nhds (by linarith))
    have hev_hi : ∀ᶠ n : ℕ in atTop,
        (1 / (n : ℝ)) * Real.log ((n : ℝ) * (1 + ρ n) * (1 - qStarRho M P (ρ n)) ^ (n - 1)) <
          Real.log (M.A (vStar M)) + ε :=
      hupper_lim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [eventually_ge_atTop 2, hev_lo, hev_c, hev_hi] with n hn hlo hc_bd hhi
    simp only [hn, ↓reduceDIte]
    have h1t0_pos : 0 < 1 - t0 := by linarith [ht0_ioo.2, inv_m_le_one M]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
    have hlo_n : c * (1 - t0) ^ n ≤ epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2 := hlo hn
    have hepsH_pos : 0 < epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2 :=
      lt_of_lt_of_le (mul_pos hc_pos (pow_pos h1t0_pos n)) hlo_n
    have hle_bic : epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2 ≤
        epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n) :=
      (epsHier_le_epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (hρ_mem n).1 (hρ_mem n).2).2
    have hepsB_pos : 0 < epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n) :=
      lt_of_lt_of_le hepsH_pos hle_bic
    have hlog_lo : Real.log (M.A (vStar M)) - ε <
        (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2) := by
      have h1 := Real.log_le_log (mul_pos hc_pos (pow_pos h1t0_pos n)) hlo_n
      rw [Real.log_mul hc_pos.ne' (pow_pos h1t0_pos n).ne', Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hn_pos.le)
      have hsimp : (1 / (n : ℝ)) * (Real.log c + (n : ℝ) * Real.log (1 - t0)) =
          Real.log c / (n : ℝ) + Real.log (1 - t0) := by field_simp [hn_pos.ne']
      linarith
    have hlog_mid : (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) (ρ n) (hρ_mem n).1 (hρ_mem n).2) ≤
        (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n)) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hepsH_pos hle_bic) (one_div_nonneg.mpr hn_pos.le)
    have hbic_le := (thm_eps_rho_bic_upper (M.withBuyers n hn) (P.withBuyers n hn) ha hpsi_mono
      (hρ_mem n).1 (hρ_mem n).2).2
    have hqsr_eq : qStarRho (M.withBuyers n hn) (P.withBuyers n hn) (ρ n) = qStarRho M P (ρ n) := rfl
    rw [hqsr_eq] at hbic_le
    have hlog_hi : (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) (ρ n)) <
        Real.log (M.A (vStar M)) + ε := by
      have h1 := Real.log_le_log hepsB_pos hbic_le
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hn_pos.le)
      exact lt_of_le_of_lt h2 hhi
    exact ⟨hlog_lo, hlog_mid, hlog_hi⟩
  refine ⟨hlog_neg, Metric.tendsto_atTop.mpr fun ε hε => ?_, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hboth ε hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hboth ε hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Exact Exponential Rate at `ρ = 0` without Uniqueness of Root (`thm_eps_zero_rate_at_zero`)**:
When `ρ_n ≡ 0`, only `MonotoneOn M.psi (Icc 0 1)` is needed (no uniqueness assumption on `vStar M`). -/
theorem thm_eps_zero_rate_at_zero (M : Market) (P : M.InverseDemand) (ha : M.a = 0)
    (hpsi_mono : MonotoneOn M.psi (Icc 0 1)) :
    Real.log (M.A (vStar M)) < 0 ∧
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) 0 le_rfl zero_lt_one)
      else 0) atTop (𝓝 (Real.log (M.A (vStar M)))) ∧
    Tendsto (fun n : ℕ => if hn : 2 ≤ n then
        (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0)
      else 0) atTop (𝓝 (Real.log (M.A (vStar M)))) := by
  obtain ⟨hq_ioo, h1q, hA_ioo, _, _, _⟩ := qStarM_spec M P ha hpsi_mono
  have hlog_neg : Real.log (M.A (vStar M)) < 0 := Real.log_neg hA_ioo.1 hA_ioo.2
  have hlog_n_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, add_zero, one_mul] at h
    exact h.comp tendsto_natCast_atTop_atTop
  have hupper_lim : Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * Real.log ((n : ℝ) * M.A (vStar M) ^ (n - 1)))
      atTop (𝓝 (Real.log (M.A (vStar M)))) := by
    have hfrac : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - ((n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      refine hinv.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]
    have hsum := hlog_n_div.add (hfrac.mul (tendsto_const_nhds (x := Real.log (M.A (vStar M)))))
    rw [one_mul, zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
    rw [Real.log_mul hn_pos.ne' (pow_pos hA_ioo.1 _).ne', Real.log_pow]
    ring
  have hboth : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      Real.log (M.A (vStar M)) - ε <
        (if hn : 2 ≤ n then (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) 0 le_rfl zero_lt_one) else 0) ∧
      (if hn : 2 ≤ n then (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) 0 le_rfl zero_lt_one) else 0) ≤
      (if hn : 2 ≤ n then (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0) else 0) ∧
      (if hn : 2 ≤ n then (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0) else 0) <
        Real.log (M.A (vStar M)) + ε := by
    intro ε hε
    have hcont_log : ContinuousAt (fun q => Real.log (1 - q)) (qStarM M) :=
      (Real.continuousAt_log (by linarith [h1q, hA_ioo.1])).comp
        ((continuous_const.sub continuous_id).continuousAt)
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_log (ε / 2) (half_pos hε)
    set t0 := qStarM M + min (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2)
    have ht0_ioo : t0 ∈ Ioo (qStarM M) (1 / (M.m : ℝ)) := by
      have hd : 0 < min (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2) :=
        lt_min (half_pos hδ₁) (half_pos (sub_pos.mpr hq_ioo.2))
      have hd2 : min (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2) ≤ (1 / (M.m : ℝ) - qStarM M) / 2 :=
        min_le_right _ _
      exact ⟨by dsimp [t0]; linarith, by dsimp [t0]; linarith⟩
    have hlog_t0 : Real.log (M.A (vStar M)) - ε / 2 < Real.log (1 - t0) := by
      have hdist : dist t0 (qStarM M) < δ₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht0_ioo.1)]
        have : t0 - qStarM M ≤ δ₁ / 2 := by dsimp [t0]; linarith [min_le_left (δ₁ / 2) ((1 / (M.m : ℝ) - qStarM M) / 2)]
        linarith
      have hb := hball hdist
      rw [Real.dist_eq, h1q, abs_lt] at hb; linarith
    obtain ⟨c, hc_pos, hev_lo⟩ := epsHier_eventually_ge_pow M P ha hpsi_mono
      (ρ := fun _ => 0) (fun _ => ⟨le_rfl, zero_lt_one⟩) tendsto_const_nhds ht0_ioo
    have hev_c : ∀ᶠ n : ℕ in atTop, -(ε / 2) < Real.log c / (n : ℝ) := by
      have hlim : Tendsto (fun n : ℕ => Real.log c / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.log c)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      exact hlim.eventually (Ioi_mem_nhds (by linarith))
    have hev_hi : ∀ᶠ n : ℕ in atTop,
        (1 / (n : ℝ)) * Real.log ((n : ℝ) * M.A (vStar M) ^ (n - 1)) <
          Real.log (M.A (vStar M)) + ε :=
      hupper_lim.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [eventually_ge_atTop 2, hev_lo, hev_c, hev_hi] with n hn hlo hc_bd hhi
    simp only [hn, ↓reduceDIte]
    have h1t0_pos : 0 < 1 - t0 := by linarith [ht0_ioo.2, inv_m_le_one M]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hn
    have hlo_n := hlo hn
    have hepsH_pos : 0 < epsHier (M.withBuyers n hn) 0 le_rfl zero_lt_one :=
      lt_of_lt_of_le (mul_pos hc_pos (pow_pos h1t0_pos n)) hlo_n
    have hle_bic := (epsHier_le_epsBIC (M.withBuyers n hn) (P.withBuyers n hn) le_rfl zero_lt_one).2
    have hepsB_pos : 0 < epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0 :=
      lt_of_lt_of_le hepsH_pos hle_bic
    have hlog_lo : Real.log (M.A (vStar M)) - ε <
        (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) 0 le_rfl zero_lt_one) := by
      have h1 := Real.log_le_log (mul_pos hc_pos (pow_pos h1t0_pos n)) hlo_n
      rw [Real.log_mul hc_pos.ne' (pow_pos h1t0_pos n).ne', Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hn_pos.le)
      have hsimp : (1 / (n : ℝ)) * (Real.log c + (n : ℝ) * Real.log (1 - t0)) =
          Real.log c / (n : ℝ) + Real.log (1 - t0) := by field_simp [hn_pos.ne']
      linarith
    have hlog_mid : (1 / (n : ℝ)) * Real.log (epsHier (M.withBuyers n hn) 0 le_rfl zero_lt_one) ≤
        (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hepsH_pos hle_bic) (one_div_nonneg.mpr hn_pos.le)
    have hbic_le := thm_eps_zero_bic_upper M P ha hpsi_mono n hn
    have hlog_hi : (1 / (n : ℝ)) * Real.log (epsBIC (M.withBuyers n hn) (P.withBuyers n hn) 0) <
        Real.log (M.A (vStar M)) + ε :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.log_le_log hepsB_pos hbic_le)
        (one_div_nonneg.mpr hn_pos.le)) hhi
    exact ⟨hlog_lo, hlog_mid, hlog_hi⟩
  refine ⟨hlog_neg, Metric.tendsto_atTop.mpr fun ε hε => ?_, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hboth ε hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn; rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (hboth ε hε)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n hn; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end FixedMLargeN

/-! ### Section 4: McAfee / Peters--Severinov Competitive Limit (`thm_mcafee_limit`) -/

section McAfeeLimit

/-! #### 4.1 Elementary Quantitative Exponential and Fubini Lemmas -/

/-- For `u ∈ [0, 1/2]`, `|log(1 - u) + u| ≤ u²`. -/
private lemma abs_log_one_sub_add_le {u : ℝ} (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) :
    |Real.log (1 - u) + u| ≤ u ^ 2 := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt g (-t / (1 - t)) t := fun t ht => by
    rw [uIcc_of_le hu0] at ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - t)) t := h1.log h1t
    have htot := hlog.add (hasDerivAt_id t)
    have hdeq : (-1) / (1 - t) + 1 = -t / (1 - t) := by field_simp [h1t]; ring
    rwa [hdeq] at htot
  have hcont_d : ContinuousOn (fun t : ℝ => -t / (1 - t)) (Icc 0 u) :=
    continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id) fun t ht => by
      change 1 - t ≠ 0; linarith [ht.2]
  have hcont_d_int : IntervalIntegrable (fun t : ℝ => -t / (1 - t)) volume 0 u :=
    hcont_d.intervalIntegrable_of_Icc hu0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_d_int
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero] at hftc
  have hle0 : g u ≤ 0 := by
    rw [← hftc]
    have h0 := intervalIntegral.integral_mono_on hu0 hcont_d_int
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht => by
        exact div_nonpos_of_nonpos_of_nonneg (by linarith [ht.1]) (by linarith [ht.2])
    simpa using h0
  have hge : -(u ^ 2) ≤ g u := by
    rw [← hftc]
    have hlin : ∫ t in (0 : ℝ)..u, (-2 * t) = -(u ^ 2) := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) u, HasDerivAt (fun x : ℝ => -(x ^ 2)) (-2 * t) t := fun t _ => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        have h2 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * t)) t := h1.neg
        rwa [show -(2 * t) = -2 * t by ring] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)]
      ring
    rw [← hlin]
    apply intervalIntegral.integral_mono_on hu0
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      hcont_d_int
    intro t ht
    have h1t_pos : 0 < 1 - t := by linarith [ht.2]
    change -2 * t ≤ -t / (1 - t)
    rw [le_div_iff₀ h1t_pos]
    nlinarith [ht.1, ht.2]
  rw [abs_le]; exact ⟨hge, hle0.trans (sq_nonneg u)⟩

/-- On `(-∞, 0]`, `exp` is `1`-Lipschitz: `|exp x - exp y| ≤ |x - y|`. -/
private lemma abs_exp_sub_exp_le_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x - y| := by
  suffices h : ∀ a b : ℝ, a ≤ b → b ≤ 0 → Real.exp b - Real.exp a ≤ b - a by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (Real.exp x), abs_sub_comm x,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
          abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h x y hxy hy
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
          abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hyx hx
  intro a b hab hb0
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope Real.exp hlt
    Real.continuous_exp.continuousOn Real.differentiable_exp.differentiableOn
  rw [Real.deriv_exp] at hslope
  have hexp_le1 : Real.exp c ≤ 1 := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (hc.2.le.trans hb0)
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope
  nlinarith [sub_pos.mpr hlt]

/-- Quantitative exponential approximation:
`|(1 - u)^N - exp(-c)| ≤ |N * u - c| + N * u²` for `u ∈ [0, 1/2]`, `c ≥ 0`. -/
private lemma abs_one_sub_pow_sub_exp_le {u : ℝ} {N : ℕ} {c : ℝ}
    (hu0 : 0 ≤ u) (hu_half : u ≤ 1 / 2) (hc0 : 0 ≤ c) :
    |(1 - u) ^ N - Real.exp (-c)| ≤ |(N : ℝ) * u - c| + (N : ℝ) * u ^ 2 := by
  have h1u_pos : 0 < 1 - u := by linarith
  have hpow_exp : (1 - u) ^ N = Real.exp ((N : ℝ) * Real.log (1 - u)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1u_pos, mul_comm]
  have hlog_np : Real.log (1 - u) ≤ 0 := Real.log_nonpos h1u_pos.le (by linarith)
  have hx_np : (N : ℝ) * Real.log (1 - u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hlog_np
  rw [hpow_exp]
  calc |Real.exp ((N : ℝ) * Real.log (1 - u)) - Real.exp (-c)|
      ≤ |(N : ℝ) * Real.log (1 - u) - (-c)| := abs_exp_sub_exp_le_of_nonpos hx_np (by linarith)
    _ = |((N : ℝ) * (Real.log (1 - u) + u)) - ((N : ℝ) * u - c)| := by ring_nf
    _ ≤ |(N : ℝ) * (Real.log (1 - u) + u)| + |(N : ℝ) * u - c| := abs_sub _ _
    _ = (N : ℝ) * |Real.log (1 - u) + u| + |(N : ℝ) * u - c| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    _ ≤ (N : ℝ) * u ^ 2 + |(N : ℝ) * u - c| := by
        gcongr; exact abs_log_one_sub_add_le hu0 hu_half
    _ = |(N : ℝ) * u - c| + (N : ℝ) * u ^ 2 := add_comm _ _

/-- Fubini swap identity for `∫_0^b (b - q) h(q) dq = ∫_0^b (∫_0^s h(u) du) ds`,
valid for EVERY `IntervalIntegrable h volume 0 b` (`0 ≤ b`). -/
private lemma integral_sub_mul_eq_integral_primitive {h : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hh : IntervalIntegrable h volume 0 b) :
    ∫ q in (0 : ℝ)..b, (b - q) * h q = ∫ s in (0 : ℝ)..b, ∫ u in (0 : ℝ)..s, h u := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let F : ℝ → ℝ → ℝ := fun s u => if u ≤ s then h u else 0
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hprod : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * h p.2) (μ.prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hh.1
    have hprod' : Integrable (fun p : ℝ × ℝ => h p.2) (μ.prod μ) := by
      simpa only [one_mul] using hprod
    have hind : Integrable (S.indicator (fun p : ℝ × ℝ => h p.2)) (μ.prod μ) := hprod'.indicator hS
    refine hind.congr (Eventually.of_forall fun p => ?_)
    simp [Set.indicator, S, Function.uncurry, F]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  have hlhs : ∫ s, (∫ u, F s u ∂μ) ∂μ = ∫ s in (0 : ℝ)..b, ∫ u in (0 : ℝ)..s, h u := by
    rw [intervalIntegral.integral_of_le hb]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [intervalIntegral.integral_of_le hs.1.le]
    have hset : Ioc (0 : ℝ) b ∩ Iic s = Ioc 0 s := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨hu0, _⟩, hus⟩; exact ⟨hu0, hus⟩
      · rintro ⟨hu0, hus⟩; exact ⟨⟨hu0, hus.trans hs.2⟩, hus⟩
    calc ∫ u in Ioc (0 : ℝ) b, F s u
        = ∫ u in Ioc (0 : ℝ) b, (Iic s).indicator h u := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
            simp [F, Set.indicator]
      _ = ∫ u in Ioc (0 : ℝ) b ∩ Iic s, h u :=
            MeasureTheory.setIntegral_indicator measurableSet_Iic
      _ = ∫ u in Ioc (0 : ℝ) s, h u := by rw [hset]
  have hrhs : ∫ u, (∫ s, F s u ∂μ) ∂μ = ∫ q in (0 : ℝ)..b, (b - q) * h q := by
    rw [intervalIntegral.integral_of_le hb]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hset : Ioc (0 : ℝ) b ∩ Ici u = Icc u b := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
      constructor
      · rintro ⟨⟨_, hsb⟩, hus⟩; exact ⟨hus, hsb⟩
      · rintro ⟨hus, hsb⟩; exact ⟨⟨lt_of_lt_of_le hu.1 hus, hsb⟩, hus⟩
    calc ∫ s in Ioc (0 : ℝ) b, F s u
        = ∫ s in Ioc (0 : ℝ) b, (Ici u).indicator (fun _ => h u) s := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
            simp [F, Set.indicator]
      _ = ∫ s in Ioc (0 : ℝ) b ∩ Ici u, h u :=
            MeasureTheory.setIntegral_indicator measurableSet_Ici
      _ = ∫ _ in Icc u b, h u := by rw [hset]
      _ = (volume.real (Icc u b)) • h u := MeasureTheory.setIntegral_const _
      _ = (b - u) * h u := by
            rw [Real.volume_real_Icc_of_le hu.2, smul_eq_mul]
  linarith [hswap, hlhs, hrhs]

/-- Elementary finite-sum helpers for `IntervalIntegrable` and `ContinuousOn`. -/
private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    have hjt : ∀ i ∈ t, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
      clear ih hj hf
      induction t using Finset.induction_on with
      | empty => simp
      | insert k u hku ihu =>
        have h1 : IntervalIntegrable (f k) volume a b := hjt k (Finset.mem_insert_self k u)
        have h2 : IntervalIntegrable (fun x => ∑ i ∈ u, f i x) volume a b :=
          ihu (fun i hi => hjt i (Finset.mem_insert_of_mem hi))
        convert h1.add h2 using 1
        ext x; exact Finset.sum_insert hku
    have hcongr : ∫ x in a..b, ∑ i ∈ insert j t, f i x =
        ∫ x in a..b, (f j x + ∑ i ∈ t, f i x) :=
      intervalIntegral.integral_congr fun x _ => Finset.sum_insert hj
    rw [hcongr, intervalIntegral.integral_add (hf j (Finset.mem_insert_self j t)) hsum_int,
        Finset.sum_insert hj, ih hjt]

private lemma continuousOn_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {E : Set ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) E) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousOn_const (c := (0 : ℝ)))
  | insert j t hj ih =>
    have h1 := hf j (Finset.mem_insert_self j t)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.add h2).congr fun x _ => ?_
    exact Finset.sum_insert hj

/-! #### 4.2 Master Cubic BIC Rate Inequality (`mcafee_bic_master_rate`) -/

/-- Explicit distribution-dependent constant `C(F) = 1953 * (fMax / fMin)² / fMin > 0`,
depending only on `(fMin, fMax)`. -/
noncomputable def mcafeeConst (M : Market) : ℝ :=
  1953 * (fMax M / fMin M) ^ 2 / fMin M

lemma mcafeeConst_pos (M : Market) : 0 < mcafeeConst M := by
  unfold mcafeeConst
  have h1 := fMin_pos M
  have h2 := fMax_pos M
  positivity

/-- Under `a = 0` and `m ≥ mCurv SM`, `δ_m := 1/m - q* ≤ (fMax / fMin) / m²`. -/
private lemma mcafee_delta_m_bound (SM : SmoothMarket) (_P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : mCurv SM ≤ m) :
    1 / (m : ℝ) - qStarM (SM.withMN m n hm hn).toMarket ≤
      (fMax SM.toMarket / fMin SM.toMarket) / (m : ℝ) ^ 2 := by
  let SM' := SM.withMN m n hm hn
  let M' := SM'.toMarket
  have hpsi_mono : MonotoneOn M'.psi (Icc 0 1) := by
    have h := smooth_psi_monotoneOn_of_ge_mCurv SM hm hn hmc
    rwa [ha] at h
  obtain ⟨hv_ioo, hv0, _, _⟩ := vStar_spec M' ha hpsi_mono
  have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
  have hfmin_pos : 0 < fMin SM.toMarket := fMin_pos SM.toMarket
  have hfv_ge : fMin SM.toMarket ≤ SM.f (vStar M') :=
    fMin_le_f SM.toMarket (by rw [ha]; exact Ioo_subset_Icc_self hv_ioo)
  have hF_nn : 0 ≤ SM.F (vStar M') :=
    (SM.toMarket.F_mem_Icc (by rw [ha]; exact Ioo_subset_Icc_self hv_ioo)).1
  have hv_le : vStar M' ≤ 1 / ((m : ℝ) * fMin SM.toMarket) := by
    have hpsi_eq : vStar M' = (1 - SM.F (vStar M')) / ((m : ℝ) * SM.f (vStar M')) := by
      unfold Market.psi at hv0
      change vStar M' - (1 - SM.F (vStar M')) / ((m : ℝ) * SM.f (vStar M')) = 0 at hv0
      linarith
    rw [hpsi_eq]
    calc (1 - SM.F (vStar M')) / ((m : ℝ) * SM.f (vStar M'))
        ≤ 1 / ((m : ℝ) * SM.f (vStar M')) :=
          div_le_div_of_nonneg_right (by linarith) (mul_nonneg hm_pos.le (hfmin_pos.le.trans hfv_ge))
      _ ≤ 1 / ((m : ℝ) * fMin SM.toMarket) :=
          one_div_le_one_div_of_le (mul_pos hm_pos hfmin_pos) (mul_le_mul_of_nonneg_left hfv_ge hm_pos.le)
  have hFv_le : SM.F (vStar M') ≤ fMax SM.toMarket * vStar M' := by
    have hF0 : SM.F 0 = 0 := by simpa [ha] using SM.hF_a
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope SM.F hv_ioo.1
      (SM.toMarket.F_continuousOn.mono (by rw [ha]; exact Icc_subset_Icc_right hv_ioo.2.le))
      (fun x hx => (SM.hF_deriv_open x ⟨by rw [ha]; exact hx.1, hx.2.trans hv_ioo.2⟩).differentiableAt.differentiableWithinAt)
    have hc_oo : c ∈ Ioo SM.a 1 := ⟨by rw [ha]; exact hc.1, hc.2.trans hv_ioo.2⟩
    have hderiv_c : deriv SM.F c = SM.f c := (SM.hF_deriv_open c hc_oo).deriv
    rw [hderiv_c, hF0, sub_zero, sub_zero, eq_div_iff hv_ioo.1.ne'] at hslope
    have hfc_le : SM.f c ≤ fMax SM.toMarket := f_le_fMax SM.toMarket (Ioo_subset_Icc_self hc_oo)
    nlinarith [hv_ioo.1]
  have hFv_bd : SM.F (vStar M') ≤ (fMax SM.toMarket / fMin SM.toMarket) / (m : ℝ) := by
    calc SM.F (vStar M') ≤ fMax SM.toMarket * vStar M' := hFv_le
      _ ≤ fMax SM.toMarket * (1 / ((m : ℝ) * fMin SM.toMarket)) :=
          mul_le_mul_of_nonneg_left hv_le (fMax_pos SM.toMarket).le
      _ = (fMax SM.toMarket / fMin SM.toMarket) / (m : ℝ) := by
          field_simp [hm_pos.ne', hfmin_pos.ne']
  have hdiff : 1 / (m : ℝ) - qStarM M' = SM.F (vStar M') / (m : ℝ) := by
    unfold qStarM; change 1 / (m : ℝ) - (1 - SM.F (vStar M')) / (m : ℝ) = SM.F (vStar M') / (m : ℝ); ring
  rw [hdiff]
  calc SM.F (vStar M') / (m : ℝ)
      ≤ ((fMax SM.toMarket / fMin SM.toMarket) / (m : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_right hFv_bd hm_pos.le
    _ = (fMax SM.toMarket / fMin SM.toMarket) / (m : ℝ) ^ 2 := by ring

/-- Under `a = 0` and `m ≥ 2 * mCurv SM`, `MR(m * q)` drops at rate at least `m / (2 * fMax)`. -/
private lemma mcafee_MR_slope_bound (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (_ha : SM.a = 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : 2 * mCurv SM ≤ m)
    {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Icc (0 : ℝ) (1 / (m : ℝ)))
    (hq₂ : q₂ ∈ Icc (0 : ℝ) (1 / (m : ℝ))) (hle : q₁ ≤ q₂) :
    ((m : ℝ) / (2 * fMax SM.toMarket)) * (q₂ - q₁) ≤
      MR (SM.withMN m n hm hn).toMarket (P.withMN m n hm hn) ((m : ℝ) * q₁) -
      MR (SM.withMN m n hm hn).toMarket (P.withMN m n hm hn) ((m : ℝ) * q₂) := by
  let SM' := SM.withMN m n hm hn
  let M' := SM'.toMarket
  let P' := P.withMN m n hm hn
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
  have hfmax_pos : 0 < fMax SM.toMarket := fMax_pos SM.toMarket
  let φ : ℝ → ℝ := fun q => MR M' P' ((m : ℝ) * q)
  have hcont : ContinuousOn φ (Icc q₁ q₂) := by
    refine (MR_continuousOn M' P').comp (continuous_const.mul continuous_id).continuousOn ?_
    intro q hq
    exact ⟨mul_nonneg hm_pos.le (hq₁.1.trans hq.1), by
      have := hq.2.trans hq₂.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
  have hderiv : ∀ q ∈ Ioo q₁ q₂,
      HasDerivAt φ ((((m : ℝ) + 1 - curvatureE SM' (P'.P ((m : ℝ) * q))) / (m : ℝ)) *
        ((-1 / SM.f (P'.P ((m : ℝ) * q))) * (m : ℝ))) q := by
    intro q hq
    have hmq_oo : (m : ℝ) * q ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨mul_pos hm_pos (lt_of_le_of_lt hq₁.1 hq.1), ?_⟩
      have := lt_of_lt_of_le hq.2 hq₂.2; rwa [lt_div_iff₀ hm_pos, mul_comm] at this
    have hP1 : P'.P 1 = SM'.a := P'.hP_one
    have hP0 : P'.P 0 = 1 := P'.hP_zero
    have hPq_oo : P'.P ((m : ℝ) * q) ∈ Ioo SM'.a 1 := by
      constructor
      · rw [← hP1]
        exact P'.hP_strictAnti (Ioo_subset_Icc_self hmq_oo) (right_mem_Icc.mpr zero_le_one) hmq_oo.2
      · rw [← hP0]
        exact P'.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hmq_oo) hmq_oo.1
    have hlin : HasDerivAt (fun x : ℝ => (m : ℝ) * x) (m : ℝ) q := by
      simpa using (hasDerivAt_id q).const_mul (m : ℝ)
    have hP_d : HasDerivAt (fun x : ℝ => P'.P ((m : ℝ) * x))
        ((-1 / SM.f (P'.P ((m : ℝ) * q))) * (m : ℝ)) q :=
      (P'.hP_deriv_open ((m : ℝ) * q) hmq_oo).comp q hlin
    exact (smooth_psi_hasDerivAt SM' hPq_oo).comp q hP_d
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hlt hcont
    (fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt)
  have hc_oo : (m : ℝ) * c ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨mul_pos hm_pos (lt_of_le_of_lt hq₁.1 hc.1), ?_⟩
    have := lt_of_lt_of_le hc.2 hq₂.2; rwa [lt_div_iff₀ hm_pos, mul_comm] at this
  have hP1' : P'.P 1 = SM.a := P'.hP_one
  have hP0' : P'.P 0 = 1 := P'.hP_zero
  have hPc_oo : P'.P ((m : ℝ) * c) ∈ Ioo SM.a 1 := by
    constructor
    · rw [← hP1']
      exact P'.hP_strictAnti (Ioo_subset_Icc_self hc_oo) (right_mem_Icc.mpr zero_le_one) hc_oo.2
    · rw [← hP0']
      exact P'.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hc_oo) hc_oo.1
  have hpsi_ge : (1 / 2 : ℝ) ≤ (((m : ℝ) + 1 - curvatureE SM' (P'.P ((m : ℝ) * c))) / (m : ℝ)) :=
    smooth_psi_deriv_ge_half_of_ge_two_mCurv SM hm hn hmc hPc_oo
  have hfc_pos : 0 < SM.f (P'.P ((m : ℝ) * c)) := SM.hf_pos _ (Ioo_subset_Icc_self hPc_oo)
  have hfc_le : SM.f (P'.P ((m : ℝ) * c)) ≤ fMax SM.toMarket :=
    f_le_fMax SM.toMarket (Ioo_subset_Icc_self hPc_oo)
  have hd_le : deriv φ c ≤ -((m : ℝ) / (2 * fMax SM.toMarket)) := by
    rw [(hderiv c hc).deriv]
    have h1 : (1 / 2 : ℝ) * ((m : ℝ) / fMax SM.toMarket) ≤
        (((m : ℝ) + 1 - curvatureE SM' (P'.P ((m : ℝ) * c))) / (m : ℝ)) *
          ((m : ℝ) / SM.f (P'.P ((m : ℝ) * c))) :=
      mul_le_mul hpsi_ge (div_le_div_of_nonneg_left hm_pos.le hfc_pos hfc_le)
        (div_nonneg hm_pos.le hfmax_pos.le) (by linarith)
    have hdiv : (1 / 2 : ℝ) * ((m : ℝ) / fMax SM.toMarket) = (m : ℝ) / (2 * fMax SM.toMarket) := by ring
    have hrew : (((m : ℝ) + 1 - curvatureE SM' (P'.P ((m : ℝ) * c))) / (m : ℝ)) *
        ((-1 / SM.f (P'.P ((m : ℝ) * c))) * (m : ℝ)) =
        -((((m : ℝ) + 1 - curvatureE SM' (P'.P ((m : ℝ) * c))) / (m : ℝ)) *
          ((m : ℝ) / SM.f (P'.P ((m : ℝ) * c)))) := by ring
    rw [hrew]; linarith
  rw [hslope, div_le_iff₀ (sub_pos.mpr hlt)] at hd_le
  dsimp only [φ] at hd_le
  linarith

/-- Piece `I₁` of `mcafee_bic_master_rate`: cubic loss on `[0, q*]` from shortfall `Δ`. -/
private lemma mcafee_I1_bound (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : 2 * mCurv SM ≤ m)
    (D : BICDeviation (SM.withMN m n hm hn).toMarket 0)
    (hgt_qs : qStarM (SM.withMN m n hm hn).toMarket < D.q0)
    {t_star Δ : ℝ} (ht_star_ge : 0 ≤ t_star)
    (ht_le_star : ∀ u ∈ Ico (0 : ℝ) (qStarM (SM.withMN m n hm hn).toMarket), D.t u ≤ t_star)
    (hΔ_def : Δ = max 0 (qStarM (SM.withMN m n hm hn).toMarket - t_star)) :
    ∫ q in (0 : ℝ)..qStarM (SM.withMN m n hm hn).toMarket,
      ((SM.withMN m n hm hn).toMarket.cournotRev (P.withMN m n hm hn).P (D.t q) q -
        (SM.withMN m n hm hn).toMarket.cournotRev (P.withMN m n hm hn).P q q) *
        (SM.withMN m n hm hn).toMarket.W q ≤
      -((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) / (12 * fMax SM.toMarket)) *
        (1 - qStarM (SM.withMN m n hm hn).toMarket) ^ (n - 2) * Δ ^ 3 := by
  let M' : Market := (SM.withMN m n hm hn).toMarket
  let P' : M'.InverseDemand := P.withMN m n hm hn
  have hm_eq : M'.m = m := rfl
  have hn_eq : M'.n = n := rfl
  have hpsi_mono : MonotoneOn M'.psi (Icc 0 1) := by
    have h := smooth_psi_monotoneOn_of_ge_mCurv SM hm hn (by omega)
    rwa [ha] at h
  let q_s := qStarM M'
  obtain ⟨hqs_ioo, _, _, hMR0, _, _⟩ := qStarM_spec M' P' ha hpsi_mono
  rw [hm_eq] at hqs_ioo hMR0
  have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
  have hfmax_pos : 0 < fMax SM.toMarket := fMax_pos SM.toMarket
  set κ := (m : ℝ) / (2 * fMax SM.toMarket)
  have hκ_pos : 0 < κ := div_pos hm_pos (mul_pos two_pos hfmax_pos)
  let h : ℝ → ℝ := fun q => ((n : ℝ) - 1) * (D.t q - q) * (1 - q) ^ (n - 2)
  have hh_int : IntervalIntegrable h volume 0 q_s := by
    have ht_int : IntervalIntegrable (fun q => D.t q - q) volume 0 q_s :=
      ((D.ht_mono.mono (Icc_subset_Icc_right hgt_qs.le)).mono (by rw [uIcc_of_le hqs_ioo.1.le])).intervalIntegrable.sub
        continuous_id.continuousOn.intervalIntegrable
    have hwt : ContinuousOn (fun q => ((n : ℝ) - 1) * (1 - q) ^ (n - 2)) (uIcc 0 q_s) :=
      (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).continuousOn
    convert ht_int.continuousOn_mul hwt using 1; ext q; dsimp [h]; ring
  have hH_le : ∀ s ∈ Icc (0 : ℝ) q_s, ∫ u in (0 : ℝ)..s, h u ≤ 0 := by
    intro s hs
    have hcongr : ∫ u in (0 : ℝ)..s, h u =
        ((n : ℝ) - 1) * ∫ u in (0 : ℝ)..s, (D.t u - u) * (1 - u) ^ (n - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro u _; dsimp [h]; ring
    rw [hcongr]
    exact mul_nonpos_of_nonneg_of_nonpos M'.n_sub_one_pos_real.le
      (D.hborder s ⟨hs.1, hs.2.trans hgt_qs.le⟩)
  let g : ℝ → ℝ := fun q => MR M' P' ((m : ℝ) * q) - κ * (q_s - q)
  have hg_cont : ContinuousOn g (Icc 0 q_s) := by
    refine ((MR_continuousOn M' P').comp (continuous_const.mul continuous_id).continuousOn ?_).sub
      (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    intro q hq
    show (m : ℝ) * q ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg hm_pos.le hq.1, by
      have := hq.2.trans hqs_ioo.2.le; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
  have hg_anti : AntitoneOn g (Icc 0 q_s) := by
    intro x hx y hy hxy
    have hbd := mcafee_MR_slope_bound SM P ha hm hn hmc
      ⟨hx.1, hx.2.trans hqs_ioo.2.le⟩ ⟨hy.1, hy.2.trans hqs_ioo.2.le⟩ hxy
    dsimp only [g, κ] at hbd ⊢; linarith
  have hg_end : g q_s = 0 := by dsimp [g]; rw [hMR0]; ring
  have hg_int_le : ∫ q in (0 : ℝ)..q_s, g q * h q ≤ 0 := by
    have h1 := cm_integral_antitone_mul_le hqs_ioo.1.le hg_cont hg_anti hh_int hH_le
    rwa [hg_end, zero_mul] at h1
  -- Step 1: Bound `I₁` by `(n * κ) * ∫_0^{q_s} H(s) ds`
  have hI1_le_H : ∫ q in (0 : ℝ)..q_s, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤
      (n : ℝ) * κ * ∫ s in (0 : ℝ)..q_s, ∫ u in (0 : ℝ)..s, h u := by
    have hint_lhs : IntervalIntegrable
        (fun q => (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q) volume 0 q_s := by
      have ht_i := (monotoneOn_cournot_integrable M' D.hq0_mem.1 P' D.ht_mono D.hdom).mono_set
        (by rw [uIcc_of_le hqs_ioo.1.le, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_right hgt_qs.le)
      have hid_i := monotoneOn_cournot_integrable M' hqs_ioo.1.le P' (fun _ _ _ _ h => h) fun q hq => by
        rw [hm_eq]
        have harg : q + ((m : ℝ) - 1) * q = (m : ℝ) * q := by ring
        rw [harg]
        exact ⟨mul_nonneg hm_pos.le hq.1, by
          have := hq.2.trans hqs_ioo.2.le; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
      exact (ht_i.sub hid_i).congr fun q _ => by ring
    have hgh_int : IntervalIntegrable (fun q => g q * h q) volume 0 q_s :=
      hh_int.continuousOn_mul (by rwa [uIcc_of_le hqs_ioo.1.le])
    have hlin_int : IntervalIntegrable (fun q => (q_s - q) * h q) volume 0 q_s :=
      hh_int.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
    have hmr_int : IntervalIntegrable (fun q => (n : ℝ) * (MR M' P' ((m : ℝ) * q) * h q)) volume 0 q_s := by
      have h1 := (hgh_int.add (hlin_int.const_mul κ)).const_mul (n : ℝ)
      refine h1.congr fun q _ => ?_; dsimp only [g]; ring
    have hstep1 : ∫ q in (0 : ℝ)..q_s, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤
        ∫ q in (0 : ℝ)..q_s, (n : ℝ) * (MR M' P' ((m : ℝ) * q) * h q) := by
      apply intervalIntegral.integral_mono_on hqs_ioo.1.le hint_lhs hmr_int
      intro q hq
      have hmq : (m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hm_pos.le hq.1, by
          have := hq.2.trans hqs_ioo.2.le; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
      have htan := cm_tangent_bound_diag M' P' (by rw [show M'.a = 0 from ha]; exact hpsi_mono)
        (D.hdom q ⟨hq.1, hq.2.trans hgt_qs.le⟩) hmq
      rw [hm_eq] at htan
      have hW := cm_W_nonneg M' (hq.2.trans (hqs_ioo.2.le.trans (by rw [← hm_eq]; exact inv_m_le_one M')))
      calc (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q
          ≤ (MR M' P' ((m : ℝ) * q) * (D.t q - q)) * M'.W q := mul_le_mul_of_nonneg_right htan hW
        _ = (n : ℝ) * (MR M' P' ((m : ℝ) * q) * h q) := by dsimp [h, Market.W]; rw [hn_eq]; ring
    have hstep2 : ∫ q in (0 : ℝ)..q_s, (n : ℝ) * (MR M' P' ((m : ℝ) * q) * h q) =
        (n : ℝ) * (∫ q in (0 : ℝ)..q_s, g q * h q) +
        (n : ℝ) * κ * (∫ q in (0 : ℝ)..q_s, (q_s - q) * h q) := by
      rw [intervalIntegral.integral_const_mul,
          show (∫ q in (0 : ℝ)..q_s, MR M' P' ((m : ℝ) * q) * h q) =
            ∫ q in (0 : ℝ)..q_s, (g q * h q + κ * ((q_s - q) * h q)) from
            intervalIntegral.integral_congr fun q _ => by dsimp only [g]; ring,
          intervalIntegral.integral_add hgh_int (hlin_int.const_mul κ),
          intervalIntegral.integral_const_mul]
      ring
    rw [hstep2, integral_sub_mul_eq_integral_primitive hqs_ioo.1.le hh_int] at hstep1
    nlinarith [M'.n_pos_real]
  -- Step 2: Bound `∫_0^{q_s} H(s) ds ≤ -((n - 1) / 6) * (1 - q_s)^(n - 2) * Δ³`
  have hH_cont : ContinuousOn (fun s => ∫ u in (0 : ℝ)..s, h u) (Icc 0 q_s) := by
    have hcont := intervalIntegral.continuousOn_primitive_interval' hh_int
      (by rw [uIcc_of_le hqs_ioo.1.le]; exact left_mem_Icc.mpr hqs_ioo.1.le)
    rwa [uIcc_of_le hqs_ioo.1.le] at hcont
  have hH_int_bd : ∫ s in (0 : ℝ)..q_s, (∫ u in (0 : ℝ)..s, h u) ≤
      -(((n : ℝ) - 1) / 6) * (1 - q_s) ^ (n - 2) * Δ ^ 3 := by
    rcases le_or_gt (q_s - t_star) 0 with hle0 | hΔ_pos
    · have hΔ0 : Δ = 0 := by rw [hΔ_def, max_eq_left hle0]
      rw [hΔ0, zero_pow (by decide : 3 ≠ 0), mul_zero]
      have h0 := intervalIntegral.integral_mono_on hqs_ioo.1.le
        (hH_cont.intervalIntegrable_of_Icc (μ := volume) hqs_ioo.1.le)
        (intervalIntegrable_const (c := (0 : ℝ))) hH_le
      simpa using h0
    · have hΔ_eq : Δ = q_s - t_star := by rw [hΔ_def, max_eq_right hΔ_pos.le]
      have hts_lt : t_star < q_s := by linarith
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hH_cont.mono (Icc_subset_Icc_right hts_lt.le)).intervalIntegrable_of_Icc (μ := volume) ht_star_ge)
        ((hH_cont.mono (Icc_subset_Icc_left ht_star_ge)).intervalIntegrable_of_Icc (μ := volume) hts_lt.le)
      have hpart1_np : ∫ s in (0 : ℝ)..t_star, ∫ u in (0 : ℝ)..s, h u ≤ 0 := by
        have h0 := intervalIntegral.integral_mono_on ht_star_ge
          ((hH_cont.mono (Icc_subset_Icc_right hts_lt.le)).intervalIntegrable_of_Icc (μ := volume) ht_star_ge)
          (intervalIntegrable_const (c := (0 : ℝ))) fun s hs => hH_le s ⟨hs.1, hs.2.trans hts_lt.le⟩
        simpa using h0
      have hH_quad : ∀ s ∈ Icc t_star q_s,
          ∫ u in (0 : ℝ)..s, h u ≤ -(((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / 2) * (s - t_star) ^ 2 := by
        intro s hs
        have hsp_u := intervalIntegral.integral_add_adjacent_intervals
          (hh_int.mono_set (by rw [uIcc_of_le ht_star_ge, uIcc_of_le hqs_ioo.1.le]; exact Icc_subset_Icc_right hts_lt.le))
          (hh_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hqs_ioo.1.le]; exact Icc_subset_Icc ht_star_ge hs.2))
        have hHt_np : ∫ u in (0 : ℝ)..t_star, h u ≤ 0 := hH_le t_star ⟨ht_star_ge, hts_lt.le⟩
        have htail_le : ∫ u in t_star..s, h u ≤
            ∫ u in t_star..s, (-(((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)) * (u - t_star)) := by
          rw [intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le hs.1]
          apply MeasureTheory.integral_mono_ae
            (hh_int.mono_set (by rw [uIcc_of_le hs.1, uIcc_of_le hqs_ioo.1.le]; exact Icc_subset_Icc ht_star_ge hs.2)).1
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable t_star s).1
          have hne_qs : ∀ᵐ u : ℝ ∂volume, u ≠ q_s := ae_iff.mpr (by simp)
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [hne_qs] with u hu_ne hu
          have hu_lt_qs : u < q_s := lt_of_le_of_ne (hu.2.trans hs.2) hu_ne
          have htu : D.t u ≤ t_star := ht_le_star u ⟨ht_star_ge.trans hu.1.le, hu_lt_qs⟩
          have hpow_ge : (1 - q_s) ^ (n - 2) ≤ (1 - u) ^ (n - 2) :=
            pow_le_pow_left₀ (by have h1m : 1 / (m : ℝ) ≤ 1 := inv_m_le_one M'; linarith [hqs_ioo.2]) (by linarith) _
          have hdiff_le : D.t u - u ≤ -(u - t_star) := by linarith
          have h1 : (D.t u - u) * (1 - u) ^ (n - 2) ≤ -(u - t_star) * (1 - q_s) ^ (n - 2) := by
            have hstepA : (D.t u - u) * (1 - u) ^ (n - 2) ≤ (-(u - t_star)) * (1 - u) ^ (n - 2) :=
              mul_le_mul_of_nonneg_right hdiff_le (pow_nonneg (by have h1m : 1 / (m : ℝ) ≤ 1 := inv_m_le_one M'; linarith [hu_lt_qs, hqs_ioo.2]) _)
            have hstepB : (-(u - t_star)) * (1 - u) ^ (n - 2) ≤ (-(u - t_star)) * (1 - q_s) ^ (n - 2) :=
              mul_le_mul_of_nonpos_left hpow_ge (by linarith [hu.1])
            exact hstepA.trans hstepB
          have hmul := mul_le_mul_of_nonneg_left h1 M'.n_sub_one_pos_real.le
          rw [hn_eq] at hmul
          change ((n : ℝ) - 1) * (D.t u - u) * (1 - u) ^ (n - 2) ≤
            -(((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)) * (u - t_star)
          linarith
        have hquad_eval : ∫ u in t_star..s, (-(((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)) * (u - t_star)) =
            -(((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / 2) * (s - t_star) ^ 2 := by
          let K : ℝ := ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)
          have hd : ∀ u ∈ uIcc t_star s,
              HasDerivAt (fun x : ℝ => -(K / 2) * (x - t_star) ^ 2) (-K * (u - t_star)) u := fun u _ => by
            have hsub : HasDerivAt (fun x : ℝ => x - t_star) 1 u := (hasDerivAt_id u).sub_const t_star
            have hsq0 : HasDerivAt (fun x : ℝ => (x - t_star) ^ 2) (((2 : ℕ) : ℝ) * (u - t_star) ^ (2 - 1) * 1) u :=
              hsub.pow 2
            have h1 : HasDerivAt (fun x : ℝ => -(K / 2) * (x - t_star) ^ 2)
                (-(K / 2) * (((2 : ℕ) : ℝ) * (u - t_star) ^ (2 - 1) * 1)) u := hsq0.const_mul (-(K / 2))
            have hdeq : -(K / 2) * (((2 : ℕ) : ℝ) * (u - t_star) ^ (2 - 1) * 1) = -K * (u - t_star) := by
              norm_num; ring
            rwa [hdeq] at h1
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _)]
          dsimp [K]; ring
        linarith
      have hpart2_le : ∫ s in t_star..q_s, ∫ u in (0 : ℝ)..s, h u ≤
          -(((n : ℝ) - 1) / 6) * (1 - q_s) ^ (n - 2) * Δ ^ 3 := by
        let K : ℝ := ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)
        have hcub : ∫ s in t_star..q_s, (-(K / 2) * (s - t_star) ^ 2) =
            -(((n : ℝ) - 1) / 6) * (1 - q_s) ^ (n - 2) * Δ ^ 3 := by
          have hd : ∀ s ∈ uIcc t_star q_s,
              HasDerivAt (fun x : ℝ => -(K / 6) * (x - t_star) ^ 3) (-(K / 2) * (s - t_star) ^ 2) s := fun s _ => by
            have hsub : HasDerivAt (fun x : ℝ => x - t_star) 1 s := (hasDerivAt_id s).sub_const t_star
            have hcu0 : HasDerivAt (fun x : ℝ => (x - t_star) ^ 3) (((3 : ℕ) : ℝ) * (s - t_star) ^ (3 - 1) * 1) s :=
              hsub.pow 3
            have h1 : HasDerivAt (fun x : ℝ => -(K / 6) * (x - t_star) ^ 3)
                (-(K / 6) * (((3 : ℕ) : ℝ) * (s - t_star) ^ (3 - 1) * 1)) s := hcu0.const_mul (-(K / 6))
            have hdeq : -(K / 6) * (((3 : ℕ) : ℝ) * (s - t_star) ^ (3 - 1) * 1) = -(K / 2) * (s - t_star) ^ 2 := by
              norm_num; ring
            rwa [hdeq] at h1
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _)]
          rw [hΔ_eq]; dsimp [K]; ring
        rw [← hcub]
        exact intervalIntegral.integral_mono_on hts_lt.le
          ((hH_cont.mono (Icc_subset_Icc_left ht_star_ge)).intervalIntegrable_of_Icc hts_lt.le)
          ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable _ _)
          hH_quad
      linarith
  calc ∫ q in (0 : ℝ)..q_s, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q
      ≤ (n : ℝ) * κ * ∫ s in (0 : ℝ)..q_s, ∫ u in (0 : ℝ)..s, h u := hI1_le_H
    _ ≤ (n : ℝ) * κ * (-(((n : ℝ) - 1) / 6) * (1 - q_s) ^ (n - 2) * Δ ^ 3) :=
        mul_le_mul_of_nonneg_left hH_int_bd (mul_nonneg M'.n_pos_real.le hκ_pos.le)
    _ = -((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) / (12 * fMax SM.toMarket)) *
          (1 - q_s) ^ (n - 2) * Δ ^ 3 := by dsimp [κ]; ring

/-- Piece `I₂` of `mcafee_bic_master_rate`: gain on `[q*, min(D.q0, 1/m)]`. -/
private lemma mcafee_I2_bound (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : 2 * mCurv SM ≤ m)
    (D : BICDeviation (SM.withMN m n hm hn).toMarket 0)
    (hgt_qs : qStarM (SM.withMN m n hm hn).toMarket < D.q0)
    {Δ : ℝ} (hΔ_nn : 0 ≤ Δ)
    (ht_ge_diff : ∀ q ∈ Icc (qStarM (SM.withMN m n hm hn).toMarket) D.q0,
      qStarM (SM.withMN m n hm hn).toMarket - Δ ≤ D.t q) :
    let M' := (SM.withMN m n hm hn).toMarket
    let P' := P.withMN m n hm hn
    let q_s := qStarM M'
    let q_hat := min D.q0 (1 / (m : ℝ))
    let δ_m := 1 / (m : ℝ) - q_s
    ∫ q in q_s..q_hat, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤
      ((n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) * fMin SM.toMarket)) * δ_m * (δ_m + Δ) := by
  intro M' P' q_s q_hat δ_m
  have hm_eq : M'.m = m := rfl
  have hn_eq : M'.n = n := rfl
  have hpsi_mono : MonotoneOn M'.psi (Icc 0 1) := by
    have h := smooth_psi_monotoneOn_of_ge_mCurv SM hm hn (by omega); rwa [ha] at h
  obtain ⟨hqs_ioo, _, _, hMR0, _, hMR_lt⟩ := qStarM_spec M' P' ha hpsi_mono
  rw [hm_eq] at hqs_ioo hMR0 hMR_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
  have h1m_le1 : 1 / (m : ℝ) ≤ 1 := inv_m_le_one M'
  have hfmin_pos : 0 < fMin SM.toMarket := fMin_pos SM.toMarket
  have hδm_pos : 0 < δ_m := sub_pos.mpr hqs_ioo.2
  have hqs_le_qh : q_s ≤ q_hat := le_min hgt_qs.le hqs_ioo.2.le
  have hqh_le_D : q_hat ≤ D.q0 := min_le_left _ _
  have hqh_le_invm : q_hat ≤ 1 / (m : ℝ) := min_le_right _ _
  have hint_t := monotoneOn_cournot_integrable M' D.hq0_mem.1 P' D.ht_mono D.hdom
  have hint_id := monotoneOn_cournot_integrable M' (inv_m_pos M').le P' (fun _ _ _ _ h => h) fun q hq => by
    rw [hm_eq] at hq ⊢
    have harg : q + ((m : ℝ) - 1) * q = (m : ℝ) * q := by ring
    rw [harg]; exact ⟨mul_nonneg hm_pos.le hq.1, by have := hq.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
  have ht_mid := hint_t.mono_set (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc hqs_ioo.1.le hqh_le_D)
  have hid_mid := hint_id.mono_set (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le (inv_m_pos M').le, hm_eq]; exact Icc_subset_Icc hqs_ioo.1.le hqh_le_invm)
  set K₂ := (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) * fMin SM.toMarket) * (δ_m + Δ)
  have hK2_nn : 0 ≤ K₂ := by
    have : 0 ≤ (1 - q_s) ^ (n - 2) := pow_nonneg (by linarith [hqs_ioo.2]) _
    have : 0 ≤ (n : ℝ) - 1 := M'.n_sub_one_pos_real.le
    dsimp [K₂]; positivity
  have hstep : ∫ q in q_s..q_hat, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤
      ∫ _ in q_s..q_hat, K₂ := by
    have hint_diff : IntervalIntegrable (fun q => (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q) volume q_s q_hat :=
      (ht_mid.sub hid_mid).congr fun q _ => by ring
    apply intervalIntegral.integral_mono_on hqs_le_qh hint_diff intervalIntegrable_const
    intro q hq
    have hqD : q ∈ Icc (0 : ℝ) D.q0 := ⟨hqs_ioo.1.le.trans hq.1, hq.2.trans hqh_le_D⟩
    have hmq : (m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hm_pos.le hqD.1, by have := hq.2.trans hqh_le_invm; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
    have htan := cm_tangent_bound_diag M' P' (by rw [show M'.a = 0 from ha]; exact hpsi_mono) (D.hdom q hqD) hmq
    rw [hm_eq] at htan
    have hMR_ge_end : -(1 / ((m : ℝ) * fMin SM.toMarket)) ≤ MR M' P' ((m : ℝ) * q) := by
      have hanti := MR_antitoneOn M' P' (by rw [show M'.a = 0 from ha]; exact hpsi_mono)
        hmq (right_mem_Icc.mpr zero_le_one) hmq.2
      have hPa : P'.P 1 = 0 := by rw [P'.hP_one]; exact ha
      have hMR1 : MR M' P' 1 = -(1 / ((m : ℝ) * SM.f 0)) := by
        rw [MR_eq M' P' (right_mem_Icc.mpr zero_le_one), hPa, hm_eq]
        change 0 - 1 / ((m : ℝ) * SM.f 0) = -(1 / ((m : ℝ) * SM.f 0)); ring
      have hf0_ge : fMin SM.toMarket ≤ SM.f 0 :=
        fMin_le_f SM.toMarket (by rw [ha]; exact left_mem_Icc.mpr zero_le_one)
      have hinv : 1 / ((m : ℝ) * SM.f 0) ≤ 1 / ((m : ℝ) * fMin SM.toMarket) :=
        one_div_le_one_div_of_le (mul_pos hm_pos hfmin_pos) (mul_le_mul_of_nonneg_left hf0_ge hm_pos.le)
      linarith
    have hMR_np : MR M' P' ((m : ℝ) * q) ≤ 0 := by
      rcases eq_or_lt_of_le hq.1 with rfl | hgt
      · exact hMR0.le
      · exact (hMR_lt q ⟨hgt, hq.2.trans hqh_le_invm⟩).le
    have hdiff_ge : -(δ_m + Δ) ≤ D.t q - q := by
      have h1 := ht_ge_diff q ⟨hq.1, hq.2.trans hqh_le_D⟩
      have h2 := hq.2.trans hqh_le_invm
      dsimp [δ_m]; linarith
    have hPi_le : M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q ≤
        (1 / ((m : ℝ) * fMin SM.toMarket)) * (δ_m + Δ) := by
      have h1 : MR M' P' ((m : ℝ) * q) * (D.t q - q) ≤
          MR M' P' ((m : ℝ) * q) * (-(δ_m + Δ)) := mul_le_mul_of_nonpos_left hdiff_ge hMR_np
      have h2 : MR M' P' ((m : ℝ) * q) * (-(δ_m + Δ)) ≤
          (-(1 / ((m : ℝ) * fMin SM.toMarket))) * (-(δ_m + Δ)) :=
        mul_le_mul_of_nonpos_right hMR_ge_end (by linarith)
      have h3 : (-(1 / ((m : ℝ) * fMin SM.toMarket))) * (-(δ_m + Δ)) =
          (1 / ((m : ℝ) * fMin SM.toMarket)) * (δ_m + Δ) := by ring
      linarith
    have hW_le : M'.W q ≤ (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) := by
      unfold Market.W; rw [hn_eq]
      have hpow : (1 - q) ^ (n - 2) ≤ (1 - q_s) ^ (n - 2) :=
        pow_le_pow_left₀ (by linarith [hq.2.trans (hqh_le_invm.trans h1m_le1)]) (by linarith [hq.1]) _
      exact mul_le_mul_of_nonneg_left hpow (mul_nonneg M'.n_pos_real.le M'.n_sub_one_pos_real.le)
    have hW_nn := cm_W_nonneg M' (hq.2.trans (hqh_le_invm.trans h1m_le1))
    calc (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q
        ≤ ((1 / ((m : ℝ) * fMin SM.toMarket)) * (δ_m + Δ)) * M'.W q := mul_le_mul_of_nonneg_right hPi_le hW_nn
      _ ≤ ((1 / ((m : ℝ) * fMin SM.toMarket)) * (δ_m + Δ)) * ((n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)) :=
          mul_le_mul_of_nonneg_left hW_le (by positivity)
      _ = K₂ := by dsimp [K₂]; ring
  rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
  have hlen : q_hat - q_s ≤ δ_m := by dsimp [δ_m]; linarith [hqh_le_invm]
  calc ∫ q in q_s..q_hat, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q
      ≤ (q_hat - q_s) * K₂ := hstep
    _ ≤ δ_m * K₂ := mul_le_mul_of_nonneg_right hlen hK2_nn
    _ = ((n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) * fMin SM.toMarket)) * δ_m * (δ_m + Δ) := by
        dsimp [K₂]; ring

/-- Piece `I₃` of `mcafee_bic_master_rate`: tail integral on `[min(D.q0, 1/m), D.q0]`. -/
private lemma mcafee_I3_bound (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : 2 * mCurv SM ≤ m)
    (D : BICDeviation (SM.withMN m n hm hn).toMarket 0)
    (_hgt_qs : qStarM (SM.withMN m n hm hn).toMarket < D.q0)
    {Δ : ℝ} (hΔ_nn : 0 ≤ Δ)
    (ht_ge_diff : ∀ q ∈ Icc (qStarM (SM.withMN m n hm hn).toMarket) D.q0,
      qStarM (SM.withMN m n hm hn).toMarket - Δ ≤ D.t q)
    (hq0_ub : D.q0 ≤ 1 / (m : ℝ) + ((1 / (m : ℝ) - qStarM (SM.withMN m n hm hn).toMarket) + Δ) / ((m : ℝ) - 1)) :
    let M' := (SM.withMN m n hm hn).toMarket
    let P' := P.withMN m n hm hn
    let q_s := qStarM M'
    let q_hat := min D.q0 (1 / (m : ℝ))
    let δ_m := 1 / (m : ℝ) - q_s
    ∫ q in q_hat..D.q0, M'.cournotRev P'.P (D.t q) q * M'.W q ≤
      (2 * (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) ^ 2 * fMin SM.toMarket)) * (δ_m + Δ) ^ 2 := by
  intro M' P' q_s q_hat δ_m
  have hm_eq : M'.m = m := rfl
  have hn_eq : M'.n = n := rfl
  have hpsi_mono : MonotoneOn M'.psi (Icc 0 1) := by
    have h := smooth_psi_monotoneOn_of_ge_mCurv SM hm hn (by omega); rwa [ha] at h
  obtain ⟨hqs_ioo, _, _, _, _, _⟩ := qStarM_spec M' P' ha hpsi_mono
  rw [hm_eq] at hqs_ioo
  have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := M'.m_sub_one_pos_real
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_ge : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by linarith
  have h1m_le1 : 1 / (m : ℝ) ≤ 1 := inv_m_le_one M'
  have hfmin_pos : 0 < fMin SM.toMarket := fMin_pos SM.toMarket
  have hδm_pos : 0 < δ_m := sub_pos.mpr hqs_ioo.2
  rcases le_or_gt D.q0 (1 / (m : ℝ)) with hle_m | hgt_m
  · rw [show q_hat = D.q0 from min_eq_left hle_m, intervalIntegral.integral_same]
    have : 0 ≤ (1 - q_s) ^ (n - 2) := pow_nonneg (by linarith [hqs_ioo.2]) _
    have : 0 ≤ (n : ℝ) - 1 := M'.n_sub_one_pos_real.le
    positivity
  · rw [show q_hat = 1 / (m : ℝ) from min_eq_right hgt_m.le]
    have hmass : D.t0 + ((m : ℝ) - 1) * D.q0 = 1 := D.hmass_zero rfl ha
    have ht0_lt_invm : D.t0 ≤ 1 / (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have h1 : ((m : ℝ) - 1) * (1 / (m : ℝ)) < ((m : ℝ) - 1) * D.q0 := mul_lt_mul_of_pos_left hgt_m hm1_pos
      have h2 : 1 - ((m : ℝ) - 1) * (1 / (m : ℝ)) = 1 / (m : ℝ) := by field_simp [hm_ne]; ring
      linarith
    have hint_t := monotoneOn_cournot_integrable M' D.hq0_mem.1 P' D.ht_mono D.hdom
    have ht_top := hint_t.mono_set (by
      rw [uIcc_of_le hgt_m.le, uIcc_of_le D.hq0_mem.1]
      exact Icc_subset_Icc_left (div_nonneg zero_le_one hm_pos.le))
    set K₃ := (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) * fMin SM.toMarket) * (δ_m + Δ)
    have hK3_nn : 0 ≤ K₃ := by
      have : 0 ≤ (1 - q_s) ^ (n - 2) := pow_nonneg (by linarith [hqs_ioo.2]) _
      have : 0 ≤ (n : ℝ) - 1 := M'.n_sub_one_pos_real.le
      dsimp [K₃]; positivity
    have hstep : ∫ q in (1 / (m : ℝ))..D.q0, M'.cournotRev P'.P (D.t q) q * M'.W q ≤
        ∫ _ in (1 / (m : ℝ))..D.q0, K₃ := by
      apply intervalIntegral.integral_mono_on hgt_m.le ht_top intervalIntegrable_const
      intro q hq
      have hqD : q ∈ Icc (0 : ℝ) D.q0 := ⟨(div_nonneg zero_le_one hm_pos.le).trans hq.1, hq.2⟩
      have hdom_q := D.hdom q hqD
      rw [hm_eq] at hdom_q
      set z := D.t q + ((m : ℝ) - 1) * q
      have hz_ge : 1 - (δ_m + Δ) ≤ z := by
        have ht_ge := ht_ge_diff q ⟨hqs_ioo.2.le.trans hq.1, hq.2⟩
        have hmq_ge : ((m : ℝ) - 1) * (1 / (m : ℝ)) ≤ ((m : ℝ) - 1) * q :=
          mul_le_mul_of_nonneg_left hq.1 hm1_pos.le
        have h1 : q_s + ((m : ℝ) - 1) * (1 / (m : ℝ)) = 1 - δ_m := by
          dsimp [δ_m]; field_simp [hm_pos.ne']; ring
        dsimp [z]; linarith
      have hPa : P'.P 1 = 0 := by rw [P'.hP_one]; exact ha
      have hPz_le : P'.P z ≤ (1 - z) / fMin SM.toMarket := by
        rcases eq_or_lt_of_le hdom_q.2 with hz1 | hz_lt1
        · rw [hz1, hPa]; simp
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope P'.P hz_lt1
          (P'.hP_cont.mono (Icc_subset_Icc_left hdom_q.1))
          (fun x hx => (P'.hP_deriv_open x ⟨lt_of_le_of_lt hdom_q.1 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
        have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hdom_q.1 hc.1, hc.2⟩
        have hd_c : deriv P'.P c = -1 / SM.f (P'.P c) := (P'.hP_deriv_open c hc01).deriv
        rw [hd_c, hPa, zero_sub, eq_div_iff (sub_pos.mpr hz_lt1).ne'] at hslope
        have hfc_ge : fMin SM.toMarket ≤ SM.f (P'.P c) :=
          fMin_le_f SM.toMarket (P'.hP_mem c (Ioo_subset_Icc_self hc01))
        have hinv : 1 / SM.f (P'.P c) ≤ 1 / fMin SM.toMarket :=
          one_div_le_one_div_of_le hfmin_pos hfc_ge
        have hPz_eq : P'.P z = (1 - z) * (1 / SM.f (P'.P c)) := by
          have : -1 / SM.f (P'.P c) * (1 - z) = -((1 - z) * (1 / SM.f (P'.P c))) := by ring
          linarith
        rw [hPz_eq]
        calc (1 - z) * (1 / SM.f (P'.P c)) ≤ (1 - z) * (1 / fMin SM.toMarket) :=
              mul_le_mul_of_nonneg_left hinv (by linarith)
          _ = (1 - z) / fMin SM.toMarket := by ring
      have hPz_le2 : P'.P z ≤ (δ_m + Δ) / fMin SM.toMarket :=
        hPz_le.trans (div_le_div_of_nonneg_right (by linarith) hfmin_pos.le)
      have hPi_le : M'.cournotRev P'.P (D.t q) q ≤ (1 / (m : ℝ)) * ((δ_m + Δ) / fMin SM.toMarket) := by
        unfold Market.cournotRev; rw [hm_eq]
        exact mul_le_mul ((D.ht_bounds q hqD).2.trans ht0_lt_invm) hPz_le2
          (M'.ha0.trans (P'.hP_mem z hdom_q).1) (div_nonneg zero_le_one hm_pos.le)
      have hW_le : M'.W q ≤ (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) := by
        unfold Market.W; rw [hn_eq]
        have hpow : (1 - q) ^ (n - 2) ≤ (1 - q_s) ^ (n - 2) :=
          pow_le_pow_left₀ (by linarith [hq.2.trans D.hq0_mem.2]) (by linarith [hq.1, hqs_ioo.2]) _
        exact mul_le_mul_of_nonneg_left hpow (mul_nonneg M'.n_pos_real.le M'.n_sub_one_pos_real.le)
      have hW_nn := cm_W_nonneg M' (hq.2.trans D.hq0_mem.2)
      calc M'.cournotRev P'.P (D.t q) q * M'.W q
          ≤ ((1 / (m : ℝ)) * ((δ_m + Δ) / fMin SM.toMarket)) * M'.W q := mul_le_mul_of_nonneg_right hPi_le hW_nn
        _ ≤ ((1 / (m : ℝ)) * ((δ_m + Δ) / fMin SM.toMarket)) * ((n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2)) :=
            mul_le_mul_of_nonneg_left hW_le (by positivity)
        _ = K₃ := by dsimp [K₃]; ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at hstep
    have hlen : D.q0 - 1 / (m : ℝ) ≤ 2 * (δ_m + Δ) / (m : ℝ) := by
      have h1 : D.q0 - 1 / (m : ℝ) ≤ (δ_m + Δ) / ((m : ℝ) - 1) := by dsimp [δ_m]; linarith
      have h2 : (δ_m + Δ) / ((m : ℝ) - 1) ≤ (δ_m + Δ) / ((m : ℝ) / 2) :=
        div_le_div_of_nonneg_left (add_nonneg hδm_pos.le hΔ_nn) (by positivity) hm1_ge
      have h3 : (δ_m + Δ) / ((m : ℝ) / 2) = 2 * (δ_m + Δ) / (m : ℝ) := by field_simp [hm_pos.ne']
      linarith
    calc ∫ q in (1 / (m : ℝ))..D.q0, M'.cournotRev P'.P (D.t q) q * M'.W q
        ≤ (D.q0 - 1 / (m : ℝ)) * K₃ := hstep
      _ ≤ (2 * (δ_m + Δ) / (m : ℝ)) * K₃ := mul_le_mul_of_nonneg_right hlen hK3_nn
      _ = (2 * (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) ^ 2 * fMin SM.toMarket)) *
            (δ_m + Δ) ^ 2 := by dsimp [K₃]; ring

/-- Pure algebraic cubic combination lemma for `mcafee_bic_master_rate`:
combines the `-Δ³`, `+δ_m(δ_m + Δ)`, and `+(δ_m + Δ)²` bounds into `1953 * (fMax/fMin)² / fMin * S`. -/
private lemma mcafee_cubic_combine {m_r n_r fmin fmax q_pow δ_m Δ : ℝ}
    (hm1 : 1 ≤ m_r) (hn_nn : 0 ≤ n_r * (n_r - 1)) (hfmin_pos : 0 < fmin) (hfmax_pos : 0 < fmax)
    (hq_nn : 0 ≤ q_pow) (hδm_nn : 0 ≤ δ_m) (hΔ_nn : 0 ≤ Δ)
    (hδm_le : δ_m ≤ (fmax / fmin) / m_r ^ 2) :
    -(n_r * (n_r - 1) * m_r / (12 * fmax)) * q_pow * Δ ^ 3 +
    (n_r * (n_r - 1) * q_pow / (m_r * fmin)) * δ_m * (δ_m + Δ) +
    (2 * n_r * (n_r - 1) * q_pow / (m_r ^ 2 * fmin)) * (δ_m + Δ) ^ 2 ≤
      (1953 * (fmax / fmin) ^ 2 / fmin) * (n_r * (n_r - 1) / m_r ^ 5) * q_pow := by
  have hm_pos : 0 < m_r := by linarith
  set α := fmax / fmin
  have hα_pos : 0 < α := div_pos hfmax_pos hfmin_pos
  set S := (n_r * (n_r - 1) / m_r ^ 5) * q_pow
  have hS_nn : 0 ≤ S := mul_nonneg (div_nonneg hn_nn (pow_nonneg hm_pos.le 5)) hq_nn
  set y := m_r ^ 2 * Δ / α
  have hy_nn : 0 ≤ y := div_nonneg (mul_nonneg (sq_nonneg _) hΔ_nn) hα_pos.le
  have hΔ_eq : Δ = α * y / m_r ^ 2 := by dsimp [y]; field_simp [hm_pos.ne', hα_pos.ne']
  have h1 : -(n_r * (n_r - 1) * m_r / (12 * fmax)) * q_pow * Δ ^ 3 =
      (-(α ^ 2 / fmin) * (y ^ 3 / 12)) * S := by
    rw [hΔ_eq]; dsimp [S, α]; field_simp [hm_pos.ne', hfmin_pos.ne', hfmax_pos.ne']
  have h2 : (n_r * (n_r - 1) * q_pow / (m_r * fmin)) * δ_m * (δ_m + Δ) ≤
      ((α ^ 2 / fmin) * (1 + y)) * S := by
    have hmul_δ : δ_m * (δ_m + Δ) ≤ (α / m_r ^ 2) * (α / m_r ^ 2 + α * y / m_r ^ 2) := by
      rw [← hΔ_eq]
      exact mul_le_mul hδm_le (add_le_add hδm_le le_rfl) (add_nonneg hδm_nn hΔ_nn)
        (div_nonneg hα_pos.le (sq_nonneg _))
    have hcoef_nn : 0 ≤ n_r * (n_r - 1) * q_pow / (m_r * fmin) :=
      div_nonneg (mul_nonneg hn_nn hq_nn) (mul_nonneg hm_pos.le hfmin_pos.le)
    have hstep := mul_le_mul_of_nonneg_left hmul_δ hcoef_nn
    have heq : (n_r * (n_r - 1) * q_pow / (m_r * fmin)) *
        ((α / m_r ^ 2) * (α / m_r ^ 2 + α * y / m_r ^ 2)) =
        ((α ^ 2 / fmin) * (1 + y)) * S := by
      dsimp [S]; field_simp [hm_pos.ne', hfmin_pos.ne']
    linarith
  have h3 : (2 * n_r * (n_r - 1) * q_pow / (m_r ^ 2 * fmin)) * (δ_m + Δ) ^ 2 ≤
      ((α ^ 2 / fmin) * (2 * (1 + y) ^ 2)) * S := by
    have hsq : (δ_m + Δ) ^ 2 ≤ (α / m_r ^ 2 + α * y / m_r ^ 2) ^ 2 := by
      rw [← hΔ_eq]
      exact pow_le_pow_left₀ (add_nonneg hδm_nn hΔ_nn) (add_le_add hδm_le le_rfl) 2
    have hcoef_nn : 0 ≤ 2 * n_r * (n_r - 1) * q_pow / (m_r ^ 2 * fmin) := by
      have : 0 ≤ 2 * (n_r * (n_r - 1)) * q_pow := mul_nonneg (mul_nonneg zero_le_two hn_nn) hq_nn
      have hrew : 2 * n_r * (n_r - 1) * q_pow = 2 * (n_r * (n_r - 1)) * q_pow := by ring
      rw [hrew]; exact div_nonneg this (mul_nonneg (sq_nonneg _) hfmin_pos.le)
    have hstep := mul_le_mul_of_nonneg_left hsq hcoef_nn
    have heq : (2 * n_r * (n_r - 1) * q_pow / (m_r ^ 2 * fmin)) *
        (α / m_r ^ 2 + α * y / m_r ^ 2) ^ 2 =
        (1 / m_r) * (((α ^ 2 / fmin) * (2 * (1 + y) ^ 2)) * S) := by
      dsimp [S]; field_simp [hm_pos.ne', hfmin_pos.ne']
    have hinv_le1 : 1 / m_r ≤ 1 := (div_le_one hm_pos).mpr hm1
    have hterm_nn : 0 ≤ ((α ^ 2 / fmin) * (2 * (1 + y) ^ 2)) * S := by positivity
    have hle := mul_le_mul_of_nonneg_right hinv_le1 hterm_nn
    linarith
  have hcubic : -(y ^ 3 / 12) + (1 + y) + 2 * (1 + y) ^ 2 ≤ 1953 := by
    rcases le_or_gt y 30 with hle30 | hgt30
    · have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy_nn 3
      nlinarith
    · nlinarith [sq_nonneg (y - 30)]
  have hsum : (-(α ^ 2 / fmin) * (y ^ 3 / 12)) * S +
      ((α ^ 2 / fmin) * (1 + y)) * S + ((α ^ 2 / fmin) * (2 * (1 + y) ^ 2)) * S ≤
      (1953 * (fmax / fmin) ^ 2 / fmin) * (n_r * (n_r - 1) / m_r ^ 5) * q_pow := by
    have hl : (-(α ^ 2 / fmin) * (y ^ 3 / 12)) * S +
        ((α ^ 2 / fmin) * (1 + y)) * S + ((α ^ 2 / fmin) * (2 * (1 + y) ^ 2)) * S =
        ((-(y ^ 3 / 12) + (1 + y) + 2 * (1 + y) ^ 2) * (α ^ 2 / fmin)) * S := by ring
    have hr : (1953 * (fmax / fmin) ^ 2 / fmin) * (n_r * (n_r - 1) / m_r ^ 5) * q_pow =
        (1953 * (α ^ 2 / fmin)) * S := by dsimp [S, α]; ring
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcubic (div_nonneg (sq_nonneg α) hfmin_pos.le)) hS_nn
  linarith

/-- **Master Cubic BIC Rate Inequality (`mcafee_bic_master_rate`, eq. `eq:bic_master_rate`)**:
Under `SmoothMarket` with `a = 0`, for EVERY `m ≥ max 2 (2 * mCurv SM)` and EVERY `n ≥ 2`,
EVERY anonymous BIC deviation `D` against `SPA(0)^m` satisfies
`R₁(D) - R*(0) ≤ C(F) * (n * (n - 1) / m⁵) * A(v_m*)^(n - 2)`,
where `C(F) = mcafeeConst SM.toMarket` depends ONLY on `(fMin, fMax)`. -/
theorem mcafee_bic_master_rate (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmc : 2 * mCurv SM ≤ m) :
    (∀ D : BICDeviation (SM.withMN m n hm hn).toMarket 0,
      pathRev (SM.withMN m n hm hn).toMarket (P.withMN m n hm hn).P 0 D.q0 D.t0 D.ell D.t -
        pathRev (SM.withMN m n hm hn).toMarket (P.withMN m n hm hn).P 0
          (qRhoM (SM.withMN m n hm hn).toMarket 0) (qRhoM (SM.withMN m n hm hn).toMarket 0) 0 id ≤
        mcafeeConst SM.toMarket * (((n : ℝ) * ((n : ℝ) - 1)) / (m : ℝ) ^ 5) *
          (SM.withMN m n hm hn).toMarket.A (vStar (SM.withMN m n hm hn).toMarket) ^ (n - 2)) ∧
    epsBIC (SM.withMN m n hm hn).toMarket (P.withMN m n hm hn) 0 ≤
      mcafeeConst SM.toMarket * (((n : ℝ) * ((n : ℝ) - 1)) / (m : ℝ) ^ 5) *
        (SM.withMN m n hm hn).toMarket.A (vStar (SM.withMN m n hm hn).toMarket) ^ (n - 2) := by
  set M' : Market := (SM.withMN m n hm hn).toMarket
  set P' : M'.InverseDemand := P.withMN m n hm hn
  have hm_eq : M'.m = m := rfl
  have hn_eq : M'.n = n := rfl
  have hpsi_mono : MonotoneOn M'.psi (Icc 0 1) := by
    have h := smooth_psi_monotoneOn_of_ge_mCurv SM hm hn (by omega); rwa [ha] at h
  set q_s := qStarM M'
  obtain ⟨hqs_ioo, h1q, _, _, hMR_ge, _⟩ := qStarM_spec M' P' ha hpsi_mono
  rw [hm_eq] at hqs_ioo hMR_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := M'.m_sub_one_pos_real
  have h1m_le1 : 1 / (m : ℝ) ≤ 1 := inv_m_le_one M'
  have hqρ0 : qRhoM M' 0 = 1 / (m : ℝ) := qRhoM_zero_of_a_zero M' ha
  set δ_m := 1 / (m : ℝ) - q_s
  have hδm_pos : 0 < δ_m := sub_pos.mpr hqs_ioo.2
  have hδm_le : δ_m ≤ (fMax SM.toMarket / fMin SM.toMarket) / (m : ℝ) ^ 2 :=
    mcafee_delta_m_bound SM P ha hm hn (by omega)
  have hmain : ∀ D : BICDeviation M' 0,
      pathRev M' P'.P 0 D.q0 D.t0 D.ell D.t - pathRev M' P'.P 0 (qRhoM M' 0) (qRhoM M' 0) 0 id ≤
        mcafeeConst SM.toMarket * (((n : ℝ) * ((n : ℝ) - 1)) / (m : ℝ) ^ 5) * M'.A (vStar M') ^ (n - 2) := by
    intro D
    rw [hqρ0, ← h1q]
    have hint_t := monotoneOn_cournot_integrable M' D.hq0_mem.1 P' D.ht_mono D.hdom
    have hint_id : IntervalIntegrable (fun q => M'.cournotRev P'.P q q * M'.W q) volume 0 (1 / (m : ℝ)) := by
      have h := monotoneOn_cournot_integrable M' (inv_m_pos M').le P' (fun _ _ _ _ h => h) fun q hq => by
        rw [hm_eq] at hq ⊢
        have harg : q + ((m : ℝ) - 1) * q = (m : ℝ) * q := by ring
        rw [harg]; exact ⟨mul_nonneg hm_pos.le hq.1, by have := hq.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
      rwa [hm_eq] at h
    rcases le_or_gt D.q0 q_s with hle_qs | hgt_qs
    · -- Case 1: `D.q0 ≤ q_s` -> `≤ 0 ≤ RHS`
      let ϱ : ℝ → ℝ := fun q => MR M' P' ((m : ℝ) * q)
      let h : ℝ → ℝ := fun q => ((n : ℝ) - 1) * (D.t q - q) * (1 - q) ^ (n - 2)
      have hϱ_cont : ContinuousOn ϱ (Icc 0 D.q0) := by
        refine (MR_continuousOn M' P').comp (continuous_const.mul continuous_id).continuousOn ?_
        intro q hq; show (m : ℝ) * q ∈ Icc (0 : ℝ) 1
        exact ⟨mul_nonneg hm_pos.le hq.1, by
          have := hq.2.trans (hle_qs.trans hqs_ioo.2.le); rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
      have hϱ_anti : AntitoneOn ϱ (Icc 0 D.q0) := by
        intro x hx y hy hxy
        exact MR_antitoneOn M' P' (by rw [show M'.a = 0 from ha]; exact hpsi_mono)
          ⟨mul_nonneg hm_pos.le hx.1, by have := hx.2.trans (hle_qs.trans hqs_ioo.2.le); rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
          ⟨mul_nonneg hm_pos.le hy.1, by have := hy.2.trans (hle_qs.trans hqs_ioo.2.le); rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
          (mul_le_mul_of_nonneg_left hxy hm_pos.le)
      have hh_int : IntervalIntegrable h volume 0 D.q0 := by
        have ht_i : IntervalIntegrable (fun q => D.t q - q) volume 0 D.q0 :=
          (D.ht_mono.mono (by rw [uIcc_of_le D.hq0_mem.1])).intervalIntegrable.sub
            continuous_id.continuousOn.intervalIntegrable
        have hwt : ContinuousOn (fun q => ((n : ℝ) - 1) * (1 - q) ^ (n - 2)) (uIcc 0 D.q0) :=
          (continuous_const.mul ((continuous_const.sub continuous_id).pow _)).continuousOn
        convert ht_i.continuousOn_mul hwt using 1; ext q; dsimp [h]; ring
      have hH_le : ∀ q ∈ Icc (0 : ℝ) D.q0, ∫ u in (0 : ℝ)..q, h u ≤ 0 := by
        intro q hq
        have hc : ∫ u in (0 : ℝ)..q, h u = ((n : ℝ) - 1) * ∫ u in (0 : ℝ)..q, (D.t u - u) * (1 - u) ^ (n - 2) := by
          rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro u _; dsimp [h]; ring
        rw [hc]; exact mul_nonpos_of_nonneg_of_nonpos M'.n_sub_one_pos_real.le (D.hborder q hq)
      have hid_0 := hint_id.mono_set (by rw [uIcc_of_le D.hq0_mem.1, uIcc_of_le (div_nonneg zero_le_one hm_pos.le)]
                                         exact Icc_subset_Icc_right (hle_qs.trans hqs_ioo.2.le))
      have hid_tail := hint_id.mono_set (by rw [uIcc_of_le (hle_qs.trans hqs_ioo.2.le), uIcc_of_le (div_nonneg zero_le_one hm_pos.le)]
                                            exact Icc_subset_Icc_left D.hq0_mem.1)
      have h0_le : ∫ q in (0 : ℝ)..D.q0, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤ 0 := by
        have hlhs : IntervalIntegrable (fun q => (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q) volume 0 D.q0 :=
          (hint_t.sub hid_0).congr fun q _ => by ring
        have hϱh := (hh_int.continuousOn_mul (by rwa [uIcc_of_le D.hq0_mem.1])).const_mul (n : ℝ)
        calc ∫ q in (0 : ℝ)..D.q0, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q
            ≤ ∫ q in (0 : ℝ)..D.q0, (n : ℝ) * (ϱ q * h q) := by
              apply intervalIntegral.integral_mono_on D.hq0_mem.1 hlhs hϱh
              intro q hq
              have hmq : (m : ℝ) * q ∈ Icc (0 : ℝ) 1 :=
                ⟨mul_nonneg hm_pos.le hq.1, by
                  have := hq.2.trans (hle_qs.trans hqs_ioo.2.le); rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
              have htan := cm_tangent_bound_diag M' P' (by rw [show M'.a = 0 from ha]; exact hpsi_mono)
                (D.hdom q hq) hmq
              rw [hm_eq] at htan
              have hW := cm_W_nonneg M' (hq.2.trans D.hq0_mem.2)
              calc (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q
                  ≤ (ϱ q * (D.t q - q)) * M'.W q := mul_le_mul_of_nonneg_right htan hW
                _ = (n : ℝ) * (ϱ q * h q) := by dsimp [h, Market.W]; rw [hn_eq]; ring
          _ = (n : ℝ) * ∫ q in (0 : ℝ)..D.q0, ϱ q * h q := intervalIntegral.integral_const_mul _ _
          _ ≤ (n : ℝ) * (ϱ D.q0 * ∫ q in (0 : ℝ)..D.q0, h q) :=
              mul_le_mul_of_nonneg_left (cm_integral_antitone_mul_le D.hq0_mem.1 hϱ_cont hϱ_anti hh_int hH_le)
                M'.n_pos_real.le
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos M'.n_pos_real.le
                (mul_nonpos_of_nonneg_of_nonpos (hMR_ge D.q0 ⟨D.hq0_mem.1, hle_qs⟩) (hH_le D.q0 ⟨D.hq0_mem.1, le_rfl⟩))
      have hsp := intervalIntegral.integral_add_adjacent_intervals hid_0 hid_tail
      have hsub : (∫ q in (0 : ℝ)..D.q0, M'.cournotRev P'.P (D.t q) q * M'.W q) -
          (∫ q in (0 : ℝ)..D.q0, M'.cournotRev P'.P q q * M'.W q) =
          ∫ q in (0 : ℝ)..D.q0, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q := by
        rw [← intervalIntegral.integral_sub hint_t hid_0]; apply intervalIntegral.integral_congr; intro q _; ring
      have htail_nn : 0 ≤ ∫ q in D.q0..(1 / (m : ℝ)), M'.cournotRev P'.P q q * M'.W q :=
        intervalIntegral.integral_nonneg (hle_qs.trans hqs_ioo.2.le) fun q hq => by
          have hmq : q + ((M'.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
            rw [hm_eq]; have harg : q + ((m : ℝ) - 1) * q = (m : ℝ) * q := by ring
            rw [harg]; exact ⟨mul_nonneg hm_pos.le (D.hq0_mem.1.trans hq.1), by
              have := hq.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
          exact mul_nonneg (mul_nonneg (D.hq0_mem.1.trans hq.1) (M'.ha0.trans (P'.hP_mem _ hmq).1))
            (cm_W_nonneg M' (hq.2.trans h1m_le1))
      have hrhs_nn : 0 ≤ mcafeeConst SM.toMarket * (((n : ℝ) * ((n : ℝ) - 1)) / (m : ℝ) ^ 5) * (1 - q_s) ^ (n - 2) := by
        have h1 : 0 ≤ (1 - q_s) ^ (n - 2) := pow_nonneg (by linarith [hqs_ioo.2]) _
        have h2 : 0 ≤ (n : ℝ) - 1 := M'.n_sub_one_pos_real.le
        have h3 := (mcafeeConst_pos SM.toMarket).le
        positivity
      unfold pathRev; simp only [mul_zero, zero_mul, zero_add, sub_zero, id_eq]
      linarith [h0_le, hsp, hsub, htail_nn, D.hell_nn, hrhs_nn]
    · -- Case 2: `q_s < D.q0`
      set t_star := sSup (D.t '' Ico (0 : ℝ) q_s)
      have hne_ts : (D.t '' Ico (0 : ℝ) q_s).Nonempty := ⟨D.t 0, 0, ⟨le_rfl, hqs_ioo.1⟩, rfl⟩
      have hbdd_ts : BddAbove (D.t '' Ico (0 : ℝ) q_s) :=
        ⟨D.t q_s, by rintro _ ⟨u, hu, rfl⟩; exact D.ht_mono ⟨hu.1, hu.2.le.trans hgt_qs.le⟩ ⟨hqs_ioo.1.le, hgt_qs.le⟩ hu.2.le⟩
      have hts_nn : 0 ≤ t_star :=
        (D.ht_bounds 0 ⟨le_rfl, D.hq0_mem.1⟩).1.trans (le_csSup hbdd_ts ⟨0, ⟨le_rfl, hqs_ioo.1⟩, rfl⟩)
      have ht_le_star : ∀ u ∈ Ico (0 : ℝ) q_s, D.t u ≤ t_star := fun u hu => le_csSup hbdd_ts ⟨u, hu, rfl⟩
      have hstar_le_t : ∀ q ∈ Icc q_s D.q0, t_star ≤ D.t q := fun q hq => by
        apply csSup_le hne_ts
        rintro _ ⟨u, hu, rfl⟩
        exact D.ht_mono ⟨hu.1, hu.2.le.trans hgt_qs.le⟩ ⟨hqs_ioo.1.le.trans hq.1, hq.2⟩ (hu.2.le.trans hq.1)
      set Δ := max 0 (q_s - t_star)
      have hΔ_nn : 0 ≤ Δ := le_max_left _ _
      have ht_ge_diff : ∀ q ∈ Icc q_s D.q0, q_s - Δ ≤ D.t q := fun q hq => by
        have h1 : q_s - t_star ≤ Δ := le_max_right _ _
        linarith [hstar_le_t q hq]
      have ht0_ge : q_s - Δ ≤ D.t0 :=
        (ht_ge_diff D.q0 ⟨hgt_qs.le, le_rfl⟩).trans (D.ht_bounds D.q0 ⟨D.hq0_mem.1, le_rfl⟩).2
      have hmass : D.t0 + ((m : ℝ) - 1) * D.q0 = 1 := D.hmass_zero rfl ha
      have hq0_ub : D.q0 ≤ 1 / (m : ℝ) + (δ_m + Δ) / ((m : ℝ) - 1) := by
        have h1 : ((m : ℝ) - 1) * (D.q0 - 1 / (m : ℝ)) - (1 / (m : ℝ) - D.t0) =
            D.t0 + ((m : ℝ) - 1) * D.q0 - 1 := by field_simp [hm_pos.ne']; ring
        have h2 : (D.q0 - 1 / (m : ℝ)) * ((m : ℝ) - 1) ≤ δ_m + Δ := by dsimp [δ_m]; linarith
        have h3 := (le_div_iff₀ hm1_pos).mpr h2
        linarith
      have hI1 := mcafee_I1_bound SM P ha hm hn hmc D hgt_qs hts_nn ht_le_star rfl
      have hI2 := mcafee_I2_bound SM P ha hm hn hmc D hgt_qs hΔ_nn ht_ge_diff
      have hI3 := mcafee_I3_bound SM P ha hm hn hmc D hgt_qs hΔ_nn ht_ge_diff hq0_ub
      set q_hat := min D.q0 (1 / (m : ℝ))
      have hqs_le_qh : q_s ≤ q_hat := le_min hgt_qs.le hqs_ioo.2.le
      have hqh_le_D : q_hat ≤ D.q0 := min_le_left _ _
      have hqh_le_invm : q_hat ≤ 1 / (m : ℝ) := min_le_right _ _
      have ht_0 := hint_t.mono_set (by rw [uIcc_of_le hqs_ioo.1.le, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_right hgt_qs.le)
      have ht_mid := hint_t.mono_set (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc hqs_ioo.1.le hqh_le_D)
      have ht_top := hint_t.mono_set (by rw [uIcc_of_le hqh_le_D, uIcc_of_le D.hq0_mem.1]; exact Icc_subset_Icc_left (hqs_ioo.1.le.trans hqs_le_qh))
      have hid_0 := hint_id.mono_set (by rw [uIcc_of_le hqs_ioo.1.le, uIcc_of_le (div_nonneg zero_le_one hm_pos.le)]; exact Icc_subset_Icc_right hqs_ioo.2.le)
      have hid_mid := hint_id.mono_set (by rw [uIcc_of_le hqs_le_qh, uIcc_of_le (div_nonneg zero_le_one hm_pos.le)]; exact Icc_subset_Icc hqs_ioo.1.le hqh_le_invm)
      have hid_top := hint_id.mono_set (by rw [uIcc_of_le hqh_le_invm, uIcc_of_le (div_nonneg zero_le_one hm_pos.le)]; exact Icc_subset_Icc_left (hqs_ioo.1.le.trans hqs_le_qh))
      have hsp_t1 := intervalIntegral.integral_add_adjacent_intervals ht_0 ht_mid
      have hsp_t2 := intervalIntegral.integral_add_adjacent_intervals (ht_0.trans ht_mid) ht_top
      have hsp_i1 := intervalIntegral.integral_add_adjacent_intervals hid_0 hid_mid
      have hsp_i2 := intervalIntegral.integral_add_adjacent_intervals (hid_0.trans hid_mid) hid_top
      have hsub_0 : (∫ q in (0 : ℝ)..q_s, M'.cournotRev P'.P (D.t q) q * M'.W q) -
          (∫ q in (0 : ℝ)..q_s, M'.cournotRev P'.P q q * M'.W q) =
          ∫ q in (0 : ℝ)..q_s, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q := by
        rw [← intervalIntegral.integral_sub ht_0 hid_0]; apply intervalIntegral.integral_congr; intro q _; ring
      have hsub_mid : (∫ q in q_s..q_hat, M'.cournotRev P'.P (D.t q) q * M'.W q) -
          (∫ q in q_s..q_hat, M'.cournotRev P'.P q q * M'.W q) =
          ∫ q in q_s..q_hat, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q := by
        rw [← intervalIntegral.integral_sub ht_mid hid_mid]; apply intervalIntegral.integral_congr; intro q _; ring
      have hid_top_nn : 0 ≤ ∫ q in q_hat..(1 / (m : ℝ)), M'.cournotRev P'.P q q * M'.W q :=
        intervalIntegral.integral_nonneg hqh_le_invm fun q hq => by
          have hmq : q + ((M'.m : ℝ) - 1) * q ∈ Icc (0 : ℝ) 1 := by
            rw [hm_eq]; have harg : q + ((m : ℝ) - 1) * q = (m : ℝ) * q := by ring
            rw [harg]; exact ⟨mul_nonneg hm_pos.le ((hqs_ioo.1.le.trans hqs_le_qh).trans hq.1), by
              have := hq.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
          exact mul_nonneg (mul_nonneg ((hqs_ioo.1.le.trans hqs_le_qh).trans hq.1) (M'.ha0.trans (P'.hP_mem _ hmq).1))
            (cm_W_nonneg M' (hq.2.trans h1m_le1))
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have h1qs_nn : 0 ≤ 1 - q_s := by linarith [hqs_ioo.2, h1m_le1]
      have hcomb := mcafee_cubic_combine hm_ge1
        (mul_nonneg M'.n_pos_real.le M'.n_sub_one_pos_real.le)
        (fMin_pos SM.toMarket) (fMax_pos SM.toMarket)
        (pow_nonneg h1qs_nn (n - 2)) hδm_pos.le hΔ_nn hδm_le
      rw [hn_eq] at hcomb
      have hI1' : ∫ q in (0 : ℝ)..q_s, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤
          -((n : ℝ) * ((n : ℝ) - 1) * (m : ℝ) / (12 * fMax SM.toMarket)) * (1 - q_s) ^ (n - 2) * Δ ^ 3 := hI1
      have hI2' : ∫ q in q_s..q_hat, (M'.cournotRev P'.P (D.t q) q - M'.cournotRev P'.P q q) * M'.W q ≤
          ((n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) * fMin SM.toMarket)) * δ_m * (δ_m + Δ) := hI2
      have hI3' : ∫ q in q_hat..D.q0, M'.cournotRev P'.P (D.t q) q * M'.W q ≤
          (2 * (n : ℝ) * ((n : ℝ) - 1) * (1 - q_s) ^ (n - 2) / ((m : ℝ) ^ 2 * fMin SM.toMarket)) * (δ_m + Δ) ^ 2 := hI3
      unfold mcafeeConst pathRev; simp only [mul_zero, zero_mul, zero_add, sub_zero, id_eq]
      change (∫ q in (0 : ℝ)..D.q0, M'.cournotRev P'.P (D.t q) q * M'.W q) - D.ell -
          (∫ q in (0 : ℝ)..(1 / (m : ℝ)), M'.cournotRev P'.P q q * M'.W q) ≤
        (1953 * (fMax SM.toMarket / fMin SM.toMarket) ^ 2 / fMin SM.toMarket) *
          (((n : ℝ) * ((n : ℝ) - 1)) / (m : ℝ) ^ 5) * (1 - q_s) ^ (n - 2)
      linarith [hI1', hI2', hI3', hsp_t1, hsp_t2, hsp_i1, hsp_i2, hsub_0, hsub_mid, hid_top_nn,
                D.hell_nn, hcomb]
  refine ⟨hmain, ?_⟩
  unfold epsBIC
  have hne : {g : ℝ | ∃ D : BICDeviation M' 0,
      g = pathRev M' P'.P 0 D.q0 D.t0 D.ell D.t -
          pathRev M' P'.P 0 (qRhoM M' 0) (qRhoM M' 0) 0 id}.Nonempty :=
    ⟨0, bicDeviation_baseline M' 0 zero_le_one, by simp [bicDeviation_baseline]⟩
  apply csSup_le hne
  rintro g ⟨D, rfl⟩
  exact hmain D

/-! #### 4.3 Baseline Seller Revenue Limit (`mcafee_baseline_rev_limit`) -/

/-- **Baseline Revenue Limit**: along `m_k, n_k → ∞` with `n_k / m_k → λ > 0` on an uncovered
market (`a = 0`), symmetric `SPA(0)` seller revenue converges to
`λ² * ∫_0^1 z * P(z) * exp(-λ * z) dz > 0`. -/
theorem mcafee_baseline_rev_limit (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k)
    {lam : ℝ} (hlam : 0 < lam)
    (hm_top : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam)) :
    0 < lam ^ 2 * ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z) ∧
    Tendsto (fun k => sellerRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket
        (SPA 0 le_rfl zero_le_one) (uniformVisit _) 0)
      atTop (𝓝 (lam ^ 2 * ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z))) := by
  have hlim_cont : ContinuousOn (fun z : ℝ => z * P.P z * Real.exp (-lam * z)) (Icc 0 1) :=
    (continuousOn_id.mul P.hP_cont).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hint_pos : 0 < ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z) := by
    apply intervalIntegral.integral_pos zero_lt_one hlim_cont
    · intro z hz
      have hPz_nn : 0 ≤ P.P z := by rw [← ha]; exact (P.hP_mem z (Ioc_subset_Icc_self hz)).1
      exact mul_nonneg (mul_nonneg hz.1.le hPz_nn) (Real.exp_pos _).le
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hP_pos : 0 < P.P (1 / 2) := by
        rw [← ha, ← P.hP_one]
        exact P.hP_strictAnti ⟨by norm_num, by norm_num⟩ (right_mem_Icc.mpr zero_le_one) (by norm_num)
      exact mul_pos (mul_pos (by norm_num) hP_pos) (Real.exp_pos _)
  have hcoef_lim : Tendsto (fun k => ((n k : ℝ) * ((n k : ℝ) - 1)) / (m k : ℝ) ^ 2) atTop (𝓝 (lam ^ 2)) := by
    have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_top
    have h2 : Tendsto (fun k => ((n k : ℝ) / (m k : ℝ)) * ((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)))
        atTop (𝓝 (lam * (lam - 0))) := hratio.mul (hratio.sub hinv)
    have hlim_eq : lam * (lam - 0) = lam ^ 2 := by ring
    rw [hlim_eq] at h2
    refine h2.congr' ?_
    filter_upwards with k
    have hm_ne : (m k : ℝ) ≠ 0 := by
      have : (2 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm2 k
      linarith
    field_simp [hm_ne]
  have hint_lim : Tendsto (fun k => ∫ z in (0 : ℝ)..1, z * P.P z * (1 - z / (m k : ℝ)) ^ (n k - 2))
      atTop (𝓝 (∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z))) := by
    have herr_lim : Tendsto (fun k =>
        |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hm_top
      have h1 : Tendsto (fun k => ((n k - 2 : ℕ) : ℝ) / (m k : ℝ)) atTop (𝓝 lam) := by
        have hsub : Tendsto (fun k => (n k : ℝ) / (m k : ℝ) - 2 * (1 / (m k : ℝ))) atTop (𝓝 (lam - 2 * 0)) :=
          hratio.sub (hinv.const_mul 2)
        rw [mul_zero, sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards with k
        have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
        rw [Nat.cast_sub (hn2 k), Nat.cast_ofNat]; field_simp [hm_ne]
      have hpart1 : Tendsto (fun k => |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam|) atTop (𝓝 0) := by
        simpa [sub_self, abs_zero] using (h1.sub (tendsto_const_nhds (x := lam))).abs
      have hpart2 : Tendsto (fun k => ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) atTop (𝓝 0) := by
        have h := h1.mul hinv
        rw [mul_zero] at h
        refine h.congr fun k => ?_; ring
      simpa using hpart1.add hpart2
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hev_err := herr_lim.eventually (Iio_mem_nhds hε)
    have hev_m := hm_top.eventually (Filter.eventually_ge_atTop (2 : ℝ))
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_err.and hev_m)
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨herr_k, hm_k⟩ := hK k hk
    have hm_pos : (0 : ℝ) < (m k : ℝ) := by linarith
    have hc_k : ContinuousOn (fun z : ℝ => z * P.P z * (1 - z / (m k : ℝ)) ^ (n k - 2)) (Icc 0 1) :=
      (continuousOn_id.mul P.hP_cont).mul
        ((continuousOn_const.sub (continuousOn_id.div_const _)).pow _)
    rw [Real.dist_eq, ← intervalIntegral.integral_sub (hc_k.intervalIntegrable_of_Icc zero_le_one)
        (hlim_cont.intervalIntegrable_of_Icc zero_le_one)]
    calc |∫ z in (0 : ℝ)..1, (z * P.P z * (1 - z / (m k : ℝ)) ^ (n k - 2) -
            z * P.P z * Real.exp (-lam * z))|
        ≤ ∫ z in (0 : ℝ)..1, |z * P.P z * (1 - z / (m k : ℝ)) ^ (n k - 2) -
            z * P.P z * Real.exp (-lam * z)| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _ in (0 : ℝ)..1, (|((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| +
            ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) := by
          apply intervalIntegral.integral_mono_on zero_le_one
            ((hc_k.sub hlim_cont).abs.intervalIntegrable_of_Icc zero_le_one)
            intervalIntegrable_const
          intro z hz
          have hP_mem := P.hP_mem z hz
          have hzP_le1 : |z * P.P z| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg hz.1 (by rw [← ha]; exact hP_mem.1))]
            calc z * P.P z ≤ 1 * 1 := mul_le_mul hz.2 hP_mem.2 (by rw [← ha]; exact hP_mem.1) zero_le_one
              _ = 1 := one_mul 1
          have hzu0 : 0 ≤ z / (m k : ℝ) := div_nonneg hz.1 hm_pos.le
          have hzu_half : z / (m k : ℝ) ≤ 1 / 2 := by
            calc z / (m k : ℝ) ≤ 1 / (m k : ℝ) := div_le_div_of_nonneg_right hz.2 hm_pos.le
              _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hm_k
          have hpow_bd := abs_one_sub_pow_sub_exp_le (N := n k - 2) (c := lam * z) hzu0 hzu_half
            (mul_nonneg hlam.le hz.1)
          have hneg : -(lam * z) = -lam * z := by ring
          rw [hneg] at hpow_bd
          have hterm1 : |((n k - 2 : ℕ) : ℝ) * (z / (m k : ℝ)) - lam * z| ≤
              |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| := by
            have heq : ((n k - 2 : ℕ) : ℝ) * (z / (m k : ℝ)) - lam * z =
                z * (((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam) := by ring
            rw [heq, abs_mul, abs_of_nonneg hz.1]
            exact mul_le_of_le_one_left (abs_nonneg _) hz.2
          have hterm2 : ((n k - 2 : ℕ) : ℝ) * (z / (m k : ℝ)) ^ 2 ≤
              ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2 := by
            have hz2 : (z / (m k : ℝ)) ^ 2 ≤ 1 / (m k : ℝ) ^ 2 := by
              rw [div_pow]; exact div_le_div_of_nonneg_right (by nlinarith [hz.1, hz.2]) (sq_nonneg _)
            calc ((n k - 2 : ℕ) : ℝ) * (z / (m k : ℝ)) ^ 2
                ≤ ((n k - 2 : ℕ) : ℝ) * (1 / (m k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hz2 (Nat.cast_nonneg _)
              _ = ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2 := by ring
          have hfac : z * P.P z * (1 - z / (m k : ℝ)) ^ (n k - 2) - z * P.P z * Real.exp (-lam * z) =
              (z * P.P z) * ((1 - z / (m k : ℝ)) ^ (n k - 2) - Real.exp (-lam * z)) := by ring
          dsimp only [Pi.sub_apply]
          rw [hfac, abs_mul]
          calc |z * P.P z| * |(1 - z / (m k : ℝ)) ^ (n k - 2) - Real.exp (-lam * z)|
              ≤ 1 * |(1 - z / (m k : ℝ)) ^ (n k - 2) - Real.exp (-lam * z)| :=
                mul_le_mul_of_nonneg_right hzP_le1 (abs_nonneg _)
            _ = |(1 - z / (m k : ℝ)) ^ (n k - 2) - Real.exp (-lam * z)| := one_mul _
            _ ≤ |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2 := by linarith
      _ = |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2 := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
      _ < ε := herr_k
  refine ⟨mul_pos (sq_pos_of_pos hlam) hint_pos, ?_⟩
  refine (hcoef_lim.mul hint_lim).congr fun k => ?_
  let Mk := (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket
  let Pk := P.withMN (m k) (n k) (hm2 k) (hn2 k)
  have hrev := int_sellerRev_symmetric_SPA Mk Pk 0 le_rfl zero_lt_one
  have hq0 : qRhoM Mk 0 = 1 / (m k : ℝ) := qRhoM_zero_of_a_zero Mk ha
  rw [hrev]
  unfold pathRev
  have hq0' : (1 - Mk.F (max 0 Mk.a)) / (Mk.m : ℝ) = 1 / (m k : ℝ) := hq0
  rw [hq0']
  simp only [mul_zero, zero_mul, zero_add, sub_zero, id_eq]
  have hm_ne : (m k : ℝ) ≠ 0 := Mk.m_pos_real.ne'
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun z : ℝ => (z / (m k : ℝ)) * P.P z * ((n k : ℝ) * ((n k : ℝ) - 1) * (1 - z / (m k : ℝ)) ^ (n k - 2)))
    hm_ne (a := (0 : ℝ)) (b := 1 / (m k : ℝ))
  have hm0 : (m k : ℝ) * 0 = 0 := mul_zero _
  have hm1 : (m k : ℝ) * (1 / (m k : ℝ)) = 1 := mul_one_div_cancel hm_ne
  rw [hm0, hm1, smul_eq_mul] at hsub
  have hcongr : ∫ q in (0 : ℝ)..(1 / (m k : ℝ)), Mk.cournotRev Pk.P q q * Mk.W q =
      ∫ q in (0 : ℝ)..(1 / (m k : ℝ)),
        ((m k : ℝ) * q / (m k : ℝ)) * P.P ((m k : ℝ) * q) *
          ((n k : ℝ) * ((n k : ℝ) - 1) * (1 - (m k : ℝ) * q / (m k : ℝ)) ^ (n k - 2)) := by
    apply intervalIntegral.integral_congr; intro q _
    unfold Market.cournotRev Market.W
    have hq_arg : q + ((m k : ℝ) - 1) * q = (m k : ℝ) * q := by ring
    have hq_div : (m k : ℝ) * q / (m k : ℝ) = q := mul_div_cancel_left₀ q hm_ne
    change q * P.P (q + ((m k : ℝ) - 1) * q) * ((n k : ℝ) * ((n k : ℝ) - 1) * (1 - q) ^ (n k - 2)) = _
    dsimp only
    rw [hq_arg, hq_div]
  rw [hcongr, hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro z _
  field_simp [hm_ne]

/-! #### 4.4 Matching Cubic Lower Bound (`mcafee_lower_bound_limit`) -/

/-- Continuity of the derivative of `reserveIncreaseRev` on `[t0, 1/m]` (`0 < t0 ≤ 1/m`). -/
private lemma reserveIncreaseRev_deriv_continuousOn (M : Market) (P : M.InverseDemand)
    {t0 : ℝ} (ht0_pos : 0 < t0) :
    ContinuousOn (fun t : ℝ =>
      ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) *
        ∫ z in ((M.m : ℝ) * t)..1,
          (P.P z + t * (-1 / M.f (P.P z))) * (1 - (z - t) / ((M.m : ℝ) - 1)) ^ (M.n - 2))
      (Icc t0 (1 / (M.m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (M.m : ℝ) := M.m_pos_real
  have hm1_pos : (0 : ℝ) < (M.m : ℝ) - 1 := M.m_sub_one_pos_real
  let Am : ℝ → ℝ := fun z => ((M.m : ℝ) - 1 - z) / ((M.m : ℝ) - 1)
  let cm : ℝ := 1 / ((M.m : ℝ) - 1)
  have hAm_cont : ContinuousOn Am (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).div_const _
  have hinvf_cont : ContinuousOn (fun z => -1 / M.f (P.P z)) (Icc 0 1) :=
    continuousOn_const.div (M.hf_cont.comp P.hP_cont fun z hz => P.hP_mem z hz)
      fun z hz => (M.hf_pos _ (P.hP_mem z hz)).ne'
  have hprim_cont : ∀ g : ℝ → ℝ, ContinuousOn g (Icc 0 1) →
      ContinuousOn (fun t => ∫ z in ((M.m : ℝ) * t)..1, g z) (Icc t0 (1 / (M.m : ℝ))) := by
    intro g hg
    have hg_int : IntervalIntegrable g volume 0 1 := hg.intervalIntegrable_of_Icc zero_le_one
    have h1 : ContinuousOn (fun u => ∫ z in (0 : ℝ)..u, g z) (Icc 0 1) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hg_int
        (by rw [uIcc_of_le zero_le_one]; exact left_mem_Icc.mpr zero_le_one)
      rwa [uIcc_of_le zero_le_one] at h
    have h2 : ContinuousOn (fun u => ∫ z in u..1, g z) (Icc 0 1) := by
      have heq : EqOn (fun u => ∫ z in u..1, g z)
          (fun u => (∫ z in (0 : ℝ)..1, g z) - ∫ z in (0 : ℝ)..u, g z) (Icc 0 1) := by
        intro u hu
        have hsp := intervalIntegral.integral_add_adjacent_intervals
          ((hg.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc (μ := volume) hu.1)
          ((hg.mono (Icc_subset_Icc_left hu.1)).intervalIntegrable_of_Icc (μ := volume) hu.2)
        linarith
      exact (continuousOn_const.sub h1).congr heq
    refine h2.comp (continuous_const.mul continuous_id).continuousOn ?_
    intro t ht; show (M.m : ℝ) * t ∈ Icc (0 : ℝ) 1
    exact ⟨mul_nonneg hm_pos.le (ht0_pos.le.trans ht.1), by
      have := ht.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this⟩
  have hdecomp : EqOn (fun t : ℝ =>
      ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) *
        ∫ z in ((M.m : ℝ) * t)..1,
          (P.P z + t * (-1 / M.f (P.P z))) * (1 - (z - t) / ((M.m : ℝ) - 1)) ^ (M.n - 2))
      (fun t =>
        ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) *
          ∑ j ∈ Finset.range (M.n - 1),
            ((M.n - 2).choose j : ℝ) * (cm * t) ^ j *
              ((∫ z in ((M.m : ℝ) * t)..1, P.P z * Am z ^ (M.n - 2 - j)) +
                t * ∫ z in ((M.m : ℝ) * t)..1, (-1 / M.f (P.P z)) * Am z ^ (M.n - 2 - j)))
      (Icc t0 (1 / (M.m : ℝ))) := by
    intro t ht
    dsimp only; congr 1
    have hmt_le1 : (M.m : ℝ) * t ≤ 1 := by have := ht.2; rwa [le_div_iff₀ hm_pos, mul_comm] at this
    have hmt_nn : 0 ≤ (M.m : ℝ) * t := mul_nonneg hm_pos.le (ht0_pos.le.trans ht.1)
    have hpow_exp : ∀ z : ℝ, (1 - (z - t) / ((M.m : ℝ) - 1)) ^ (M.n - 2) =
        ∑ j ∈ Finset.range (M.n - 1),
          ((M.n - 2).choose j : ℝ) * (cm * t) ^ j * Am z ^ (M.n - 2 - j) := by
      intro z
      have h1 : 1 - (z - t) / ((M.m : ℝ) - 1) = cm * t + Am z := by
        dsimp [cm, Am]; field_simp [hm1_pos.ne']; ring
      have hn1 : M.n - 2 + 1 = M.n - 1 := by have := M.hn; omega
      rw [h1, add_pow, hn1]
      apply Finset.sum_congr rfl; intro j _; ring
    have hterm_int : ∀ j ∈ Finset.range (M.n - 1),
        IntervalIntegrable (fun z => (P.P z + t * (-1 / M.f (P.P z))) *
          (((M.n - 2).choose j : ℝ) * (cm * t) ^ j * Am z ^ (M.n - 2 - j))) volume ((M.m : ℝ) * t) 1 := by
      intro j _
      exact (((P.hP_cont.add (continuousOn_const.mul hinvf_cont)).mul
        ((continuousOn_const.mul (hAm_cont.pow _)))).mono (Icc_subset_Icc_left hmt_nn)).intervalIntegrable_of_Icc hmt_le1
    have hcongr_in : ∫ z in ((M.m : ℝ) * t)..1,
          (P.P z + t * (-1 / M.f (P.P z))) * (1 - (z - t) / ((M.m : ℝ) - 1)) ^ (M.n - 2) =
        ∫ z in ((M.m : ℝ) * t)..1, ∑ j ∈ Finset.range (M.n - 1),
          (P.P z + t * (-1 / M.f (P.P z))) *
            (((M.n - 2).choose j : ℝ) * (cm * t) ^ j * Am z ^ (M.n - 2 - j)) := by
      apply intervalIntegral.integral_congr; intro z _
      dsimp only; rw [hpow_exp z, Finset.mul_sum]
    rw [hcongr_in, intervalIntegral_finset_sum _ _ hterm_int]
    apply Finset.sum_congr rfl; intro j _
    have hi1 : IntervalIntegrable (fun z => P.P z * Am z ^ (M.n - 2 - j)) volume ((M.m : ℝ) * t) 1 :=
      ((P.hP_cont.mul (hAm_cont.pow _)).mono (Icc_subset_Icc_left hmt_nn)).intervalIntegrable_of_Icc hmt_le1
    have hi2 : IntervalIntegrable (fun z => (-1 / M.f (P.P z)) * Am z ^ (M.n - 2 - j)) volume ((M.m : ℝ) * t) 1 :=
      ((hinvf_cont.mul (hAm_cont.pow _)).mono (Icc_subset_Icc_left hmt_nn)).intervalIntegrable_of_Icc hmt_le1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 (hi2.const_mul t),
        ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro z _; ring
  refine ContinuousOn.congr ?_ hdecomp
  refine continuousOn_const.mul (continuousOn_finset_sum' (Finset.range (M.n - 1))
    (fun j t => ((M.n - 2).choose j : ℝ) * (cm * t) ^ j *
      ((∫ z in ((M.m : ℝ) * t)..1, P.P z * Am z ^ (M.n - 2 - j)) +
        t * ∫ z in ((M.m : ℝ) * t)..1, (-1 / M.f (P.P z)) * Am z ^ (M.n - 2 - j)))
    fun j _ => ?_)
  exact (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow j)).mul
    ((hprim_cont _ (P.hP_cont.mul (hAm_cont.pow _))).add
      (continuousOn_id.mul (hprim_cont _ (hinvf_cont.mul (hAm_cont.pow _)))))

/-- Generic affine-rescaling change of variables `c * ∫_{a - b/c}^a f(t) dt = ∫_0^b f(a - s/c) ds`. -/
private lemma integral_affine_sub_div (f : ℝ → ℝ) {a b c : ℝ} (hc : c ≠ 0) :
    c * ∫ t in (a - b / c)..a, f t = ∫ s in (0 : ℝ)..b, f (a - s / c) := by
  have h1 := intervalIntegral.integral_comp_mul_left (fun w : ℝ => f (a - w))
    (inv_ne_zero hc) (a := (0 : ℝ)) (b := b)
  have h2 := intervalIntegral.integral_comp_sub_left f a (a := (0 : ℝ)) (b := b / c)
  have ha0 : c⁻¹ * 0 = 0 := mul_zero _
  have hb : c⁻¹ * b = b / c := by ring
  rw [ha0, hb, inv_inv, smul_eq_mul, h2, sub_zero] at h1
  rw [← h1]
  apply intervalIntegral.integral_congr; intro s _
  show f (a - c⁻¹ * s) = f (a - s / c)
  congr 1; ring

/-- Exact double-integral representation of `m³ * (R^S(1/m - 2/m²) - R*(0))` for `a = 0, m ≥ 3`. -/
private lemma reserveIncreaseRev_sub_baseline_eq_double_integral
    (M : Market) (P : M.InverseDemand) (ha : M.a = 0) (hm3 : 3 ≤ M.m) :
    let t0 : ℝ := 1 / (M.m : ℝ) - 2 / (M.m : ℝ) ^ 2
    (M.m : ℝ) ^ 3 * (reserveIncreaseRev M P.P 0 t0 - baselineRev M P.P) =
      (((M.n : ℝ) * ((M.n : ℝ) - 1)) / ((M.m : ℝ) * ((M.m : ℝ) - 1))) *
        ∫ s in (0 : ℝ)..2, ∫ y in (0 : ℝ)..s,
          (-(M.m : ℝ) * P.P (1 - y / (M.m : ℝ)) +
            (1 - s / (M.m : ℝ)) / M.f (P.P (1 - y / (M.m : ℝ)))) *
          (1 - (1 / (M.m : ℝ) - ((M.m : ℝ) * y - s) / ((M.m : ℝ) ^ 2 * ((M.m : ℝ) - 1)))) ^ (M.n - 2) := by
  intro t0
  have hm_pos : (0 : ℝ) < (M.m : ℝ) := M.m_pos_real
  have hm3R : (3 : ℝ) ≤ (M.m : ℝ) := by exact_mod_cast hm3
  have hm1_pos : (0 : ℝ) < (M.m : ℝ) - 1 := M.m_sub_one_pos_real
  have hρ0 : M.rhoStar = 0 := by unfold Market.rhoStar; simp [ha]
  have ht0_pos : 0 < t0 := by
    dsimp [t0]; rw [sub_pos, div_lt_div_iff₀ (sq_pos_of_pos hm_pos) hm_pos]; nlinarith
  have ht0_lt : t0 < 1 / (M.m : ℝ) := by
    dsimp [t0]; linarith [div_pos two_pos (sq_pos_of_pos hm_pos)]
  let dR : ℝ → ℝ := fun t =>
    ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) *
      ∫ z in ((M.m : ℝ) * t)..1,
        (P.P z + t * (-1 / M.f (P.P z))) * (1 - (z - t) / ((M.m : ℝ) - 1)) ^ (M.n - 2)
  have hdR_cont : ContinuousOn dR (Icc t0 (1 / (M.m : ℝ))) :=
    reserveIncreaseRev_deriv_continuousOn M P ht0_pos
  have hftc : ∫ t in t0..(1 / (M.m : ℝ)), dR t =
      reserveIncreaseRev M P.P 0 (1 / (M.m : ℝ)) - reserveIncreaseRev M P.P 0 t0 := by
    have hcont := (reserveIncreaseRev_continuousOn M P).mono (Icc_subset_Icc_left ht0_pos.le)
    rw [hρ0] at hcont
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0_lt.le hcont
      (fun t ht => by
        have hd := reserveIncreaseRev_hasDerivAt M P ⟨ht0_pos.trans ht.1, ht.2⟩
        simp only [hρ0, zero_mul, mul_zero, zero_add] at hd
        exact hd)
      (hdR_cont.intervalIntegrable_of_Icc ht0_lt.le)
  have hat_end : reserveIncreaseRev M P.P 0 (1 / (M.m : ℝ)) = baselineRev M P.P := by
    unfold reserveIncreaseRev baselineRev pathRev
    rw [hρ0]
    have hq : (1 - 1 / (M.m : ℝ)) / ((M.m : ℝ) - 1) = 1 / (M.m : ℝ) := by
      field_simp [hm_pos.ne', hm1_pos.ne']
    rw [hq]; dsimp only
    simp only [zero_mul, mul_zero, zero_add, sub_zero, id_eq]
    apply intervalIntegral.integral_congr; intro q hq'
    rw [uIcc_of_le (inv_m_pos M).le] at hq'
    dsimp only
    rw [reserveIncreasePath, min_eq_left hq'.2]
  have hneg_ftc : reserveIncreaseRev M P.P 0 t0 - baselineRev M P.P =
      ∫ t in t0..(1 / (M.m : ℝ)), (-dR t) := by
    rw [intervalIntegral.integral_neg]; linarith [hftc, hat_end]
  have houter : (M.m : ℝ) ^ 2 * ∫ t in t0..(1 / (M.m : ℝ)), (-dR t) =
      ∫ s in (0 : ℝ)..2, (-dR (1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2)) :=
    integral_affine_sub_div (fun t => -dR t) (sq_pos_of_pos hm_pos).ne'
  have hinner : ∀ s ∈ uIcc (0 : ℝ) 2,
      (M.m : ℝ) * (-dR (1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2)) =
        (((M.n : ℝ) * ((M.n : ℝ) - 1)) / ((M.m : ℝ) * ((M.m : ℝ) - 1))) *
          ∫ y in (0 : ℝ)..s,
            (-(M.m : ℝ) * P.P (1 - y / (M.m : ℝ)) +
              (1 - s / (M.m : ℝ)) / M.f (P.P (1 - y / (M.m : ℝ)))) *
            (1 - (1 / (M.m : ℝ) - ((M.m : ℝ) * y - s) / ((M.m : ℝ) ^ 2 * ((M.m : ℝ) - 1)))) ^ (M.n - 2) := by
    intro s _
    set ts := 1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2
    have hmts : (M.m : ℝ) * ts = 1 - s / (M.m : ℝ) := by dsimp [ts]; field_simp [hm_pos.ne']
    let H : ℝ → ℝ := fun z =>
      (-P.P z + ts / M.f (P.P z)) * (1 - (z - ts) / ((M.m : ℝ) - 1)) ^ (M.n - 2)
    have hdR_neg : -dR ts = ((M.n : ℝ) * ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) * ∫ z in (1 - s / (M.m : ℝ))..1, H z := by
      dsimp only [dR]; rw [hmts, ← mul_neg, ← intervalIntegral.integral_neg]
      congr 1; apply intervalIntegral.integral_congr; intro z _; dsimp [H]; ring
    have hscale : (M.m : ℝ) * ∫ z in (1 - s / (M.m : ℝ))..1, H z =
        ∫ y in (0 : ℝ)..s, H (1 - y / (M.m : ℝ)) :=
      integral_affine_sub_div H hm_pos.ne'
    have hpull : (M.m : ℝ) * (-dR ts) =
        (((M.n : ℝ) * ((M.n : ℝ) - 1)) / ((M.m : ℝ) * ((M.m : ℝ) - 1))) *
          ∫ y in (0 : ℝ)..s, (M.m : ℝ) * H (1 - y / (M.m : ℝ)) := by
      rw [hdR_neg, ← mul_assoc, mul_comm (M.m : ℝ), mul_assoc, hscale,
          intervalIntegral.integral_const_mul]
      field_simp [hm_pos.ne', hm1_pos.ne']
    rw [hpull]; congr 1
    apply intervalIntegral.integral_congr; intro y _
    dsimp only [H, ts]
    have harg1 : (M.m : ℝ) * (-P.P (1 - y / (M.m : ℝ)) +
        (1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2) / M.f (P.P (1 - y / (M.m : ℝ)))) =
        -(M.m : ℝ) * P.P (1 - y / (M.m : ℝ)) + (1 - s / (M.m : ℝ)) / M.f (P.P (1 - y / (M.m : ℝ))) := by
      field_simp [hm_pos.ne']
    have harg2 : (1 - y / (M.m : ℝ) - (1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2)) / ((M.m : ℝ) - 1) =
        1 / (M.m : ℝ) - ((M.m : ℝ) * y - s) / ((M.m : ℝ) ^ 2 * ((M.m : ℝ) - 1)) := by
      field_simp [hm_pos.ne', hm1_pos.ne']; ring
    rw [← mul_assoc, harg1, harg2]
  calc (M.m : ℝ) ^ 3 * (reserveIncreaseRev M P.P 0 t0 - baselineRev M P.P)
      = (M.m : ℝ) * ((M.m : ℝ) ^ 2 * ∫ t in t0..(1 / (M.m : ℝ)), (-dR t)) := by rw [hneg_ftc]; ring
    _ = (M.m : ℝ) * ∫ s in (0 : ℝ)..2, (-dR (1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2)) := by rw [houter]
    _ = ∫ s in (0 : ℝ)..2, (M.m : ℝ) * (-dR (1 / (M.m : ℝ) - s / (M.m : ℝ) ^ 2)) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ = ∫ s in (0 : ℝ)..2, (((M.n : ℝ) * ((M.n : ℝ) - 1)) / ((M.m : ℝ) * ((M.m : ℝ) - 1))) *
          ∫ y in (0 : ℝ)..s,
            (-(M.m : ℝ) * P.P (1 - y / (M.m : ℝ)) +
              (1 - s / (M.m : ℝ)) / M.f (P.P (1 - y / (M.m : ℝ)))) *
            (1 - (1 / (M.m : ℝ) - ((M.m : ℝ) * y - s) / ((M.m : ℝ) ^ 2 * ((M.m : ℝ) - 1)))) ^ (M.n - 2) :=
        intervalIntegral.integral_congr hinner
    _ = _ := intervalIntegral.integral_const_mul _ _

/-- Pure real exponential-factor bound for `mcafee_G_unif_tendsto`. -/
private lemma mcafee_G_factorB_bound {m_r lam s y : ℝ} {N : ℕ}
    (hm6 : 6 ≤ m_r) (hlam : 0 < lam) (hs : s ∈ Icc (0 : ℝ) 2) (hy : y ∈ Icc (0 : ℝ) s) :
    let u := 1 / m_r - (m_r * y - s) / (m_r ^ 2 * (m_r - 1))
    |(1 - u) ^ N| ≤ 1 ∧
    |(1 - u) ^ N - Real.exp (-lam)| ≤
      |(N : ℝ) / m_r - lam| + 6 * (N : ℝ) / m_r ^ 2 + 4 * (N : ℝ) / m_r ^ 2 := by
  intro u
  have hm_pos : 0 < m_r := by linarith
  have hm1_pos : 0 < m_r - 1 := by linarith
  have hy2 : y ≤ 2 := hy.2.trans hs.2
  have hu_nn : 0 ≤ u := by
    dsimp [u]
    have h1 : (m_r * y - s) / (m_r ^ 2 * (m_r - 1)) ≤ 2 * m_r / (m_r ^ 2 * (m_r - 1)) :=
      div_le_div_of_nonneg_right (by nlinarith [hs.1, hy2]) (mul_nonneg (sq_nonneg _) hm1_pos.le)
    have h2 : 2 * m_r / (m_r ^ 2 * (m_r - 1)) ≤ 1 / m_r := by
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm_pos) hm1_pos) hm_pos]; nlinarith
    linarith
  have hu_le : u ≤ 2 / m_r := by
    dsimp [u]
    have h1 : -((m_r * y - s) / (m_r ^ 2 * (m_r - 1))) ≤ 2 / (m_r ^ 2 * (m_r - 1)) := by
      rw [← neg_div]; apply div_le_div_of_nonneg_right (by nlinarith [hy.1, hs.2]) (mul_nonneg (sq_nonneg _) hm1_pos.le)
    have h2 : 2 / (m_r ^ 2 * (m_r - 1)) ≤ 1 / m_r := by
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm_pos) hm1_pos) hm_pos]; nlinarith
    have h3 : 1 / m_r + 1 / m_r = 2 / m_r := by ring
    linarith
  have hu_half : u ≤ 1 / 2 := hu_le.trans (by rw [div_le_div_iff₀ hm_pos two_pos]; linarith)
  have hle1 : |(1 - u) ^ N| ≤ 1 := by
    rw [abs_of_nonneg (pow_nonneg (by linarith) _)]
    exact pow_le_one₀ (by linarith) (by linarith)
  refine ⟨hle1, ?_⟩
  have h1 := abs_one_sub_pow_sub_exp_le (N := N) (c := lam) hu_nn hu_half hlam.le
  have hdiff_u : |u - 1 / m_r| ≤ 6 / m_r ^ 2 := by
    have heq : u - 1 / m_r = -((m_r * y - s) / (m_r ^ 2 * (m_r - 1))) := by dsimp [u]; ring
    rw [heq, abs_neg, abs_div, abs_of_pos (mul_pos (sq_pos_of_pos hm_pos) hm1_pos)]
    have hnum : |m_r * y - s| ≤ 3 * m_r := by rw [abs_le]; constructor <;> nlinarith [hs.1, hs.2, hy.1, hy2]
    calc |m_r * y - s| / (m_r ^ 2 * (m_r - 1))
        ≤ (3 * m_r) / (m_r ^ 2 * (m_r - 1)) := div_le_div_of_nonneg_right hnum (mul_nonneg (sq_nonneg _) hm1_pos.le)
      _ ≤ 6 / m_r ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm_pos) hm1_pos) (sq_pos_of_pos hm_pos)]
          nlinarith [sq_pos_of_pos hm_pos]
  have ht1 : |(N : ℝ) * u - lam| ≤ |(N : ℝ) / m_r - lam| + 6 * (N : ℝ) / m_r ^ 2 := by
    have hsp : (N : ℝ) * u - lam = ((N : ℝ) / m_r - lam) + (N : ℝ) * (u - 1 / m_r) := by ring
    rw [hsp]
    have hstep1 : |((N : ℝ) / m_r - lam) + (N : ℝ) * (u - 1 / m_r)| ≤
        |(N : ℝ) / m_r - lam| + |(N : ℝ) * (u - 1 / m_r)| := abs_add_le _ _
    have hstep2 : |(N : ℝ) * (u - 1 / m_r)| ≤ 6 * (N : ℝ) / m_r ^ 2 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      have hm := mul_le_mul_of_nonneg_left hdiff_u (Nat.cast_nonneg N)
      have heq : (N : ℝ) * (6 / m_r ^ 2) = 6 * (N : ℝ) / m_r ^ 2 := by ring
      linarith
    linarith
  have ht2 : (N : ℝ) * u ^ 2 ≤ 4 * (N : ℝ) / m_r ^ 2 := by
    have hu2 : u ^ 2 ≤ (2 / m_r) ^ 2 := pow_le_pow_left₀ hu_nn hu_le 2
    have hm := mul_le_mul_of_nonneg_left hu2 (Nat.cast_nonneg N)
    have heq : (N : ℝ) * (2 / m_r) ^ 2 = 4 * (N : ℝ) / m_r ^ 2 := by ring
    linarith
  linarith

/-- Uniform convergence of the double-integral kernel `G k s y` on `0 ≤ y ≤ s ≤ 2`. -/
private lemma mcafee_G_unif_tendsto (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k)
    {lam : ℝ} (hlam : 0 < lam)
    (hm_top : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam)) :
    ∀ ε > 0, ∀ᶠ k in atTop, ∀ s ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) s,
      |((-(m k : ℝ) * P.P (1 - y / (m k : ℝ)) +
          (1 - s / (m k : ℝ)) / SM.f (P.P (1 - y / (m k : ℝ)))) *
        (1 - (1 / (m k : ℝ) - ((m k : ℝ) * y - s) / ((m k : ℝ) ^ 2 * ((m k : ℝ) - 1)))) ^ (n k - 2)) -
        ((1 - y) / SM.f 0) * Real.exp (-lam)| ≤ ε := by
  have hf0_pos : 0 < SM.f 0 := by simpa [ha] using SM.hf_pos SM.a (left_mem_Icc.mpr SM.ha1.le)
  have hfmin_pos : 0 < fMin SM.toMarket := fMin_pos SM.toMarket
  have hinvf_cont : ContinuousOn (fun z => 1 / SM.f (P.P z)) (Icc 0 1) :=
    continuousOn_const.div (SM.hf_cont.comp P.hP_cont fun z hz => P.hP_mem z hz)
      fun z hz => (SM.hf_pos _ (P.hP_mem z hz)).ne'
  have hinvf_at1 : ContinuousWithinAt (fun z => 1 / SM.f (P.P z)) (Icc 0 1) 1 :=
    hinvf_cont 1 (right_mem_Icc.mpr zero_le_one)
  have hinvf_val1 : (1 : ℝ) / SM.f (P.P 1) = 1 / SM.f 0 := by rw [P.hP_one, ha]
  intro ε hε
  set η := min 1 (ε / 12)
  have hη_pos : 0 < η := lt_min zero_lt_one (by positivity)
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousWithinAt_iff.mp hinvf_at1 η hη_pos
  have hpow_err_lim : Tendsto (fun k =>
      (|((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| +
        6 * ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) +
        4 * ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_top
    have h1 : Tendsto (fun k => ((n k - 2 : ℕ) : ℝ) / (m k : ℝ)) atTop (𝓝 lam) := by
      have hsub : Tendsto (fun k => (n k : ℝ) / (m k : ℝ) - 2 * (1 / (m k : ℝ))) atTop (𝓝 (lam - 2 * 0)) :=
        hratio.sub (hinv.const_mul 2)
      rw [mul_zero, sub_zero] at hsub
      refine hsub.congr fun k => ?_
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
      rw [Nat.cast_sub (hn2 k), Nat.cast_ofNat]; field_simp [hm_ne]
    have hpart1 : Tendsto (fun k => |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam|) atTop (𝓝 0) := by
      simpa [sub_self, abs_zero] using (h1.sub (tendsto_const_nhds (x := lam))).abs
    have hpart2 : Tendsto (fun k => ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) atTop (𝓝 0) := by
      have h := h1.mul hinv; rw [mul_zero] at h; refine h.congr fun k => ?_; ring
    have htot := (hpart1.add (hpart2.const_mul 6)).add (hpart2.const_mul 4)
    simp only [mul_zero, add_zero] at htot
    refine htot.congr fun k => ?_; ring
  have hev_m : ∀ᶠ k in atTop, max 6 (max (4 / δ) (8 / (fMin SM.toMarket * ε))) ≤ (m k : ℝ) :=
    hm_top.eventually (Filter.eventually_ge_atTop _)
  have hev_pow := hpow_err_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε * fMin SM.toMarket / 12))
  filter_upwards [hev_m, hev_pow] with k hmk hpow_k s hs y hy
  have hm6 : (6 : ℝ) ≤ (m k : ℝ) := le_trans (le_max_left _ _) hmk
  have hm_δ : 4 / δ ≤ (m k : ℝ) := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hmk
  have hm_ε : 8 / (fMin SM.toMarket * ε) ≤ (m k : ℝ) :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hmk
  have hm_pos : (0 : ℝ) < (m k : ℝ) := by linarith
  have hy2 : y ≤ 2 := hy.2.trans hs.2
  have hzym : 1 - y / (m k : ℝ) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨?_, by linarith [div_nonneg hy.1 hm_pos.le]⟩
    have : y / (m k : ℝ) ≤ 2 / 6 := div_le_div₀ (by norm_num) hy2 (by norm_num) hm6
    linarith
  have hdist_y : dist (1 - y / (m k : ℝ)) 1 < δ := by
    rw [Real.dist_eq, show 1 - y / (m k : ℝ) - 1 = -(y / (m k : ℝ)) by ring, abs_neg,
        abs_of_nonneg (div_nonneg hy.1 hm_pos.le)]
    have h1 : y / (m k : ℝ) ≤ 2 / (4 / δ) := div_le_div₀ (by norm_num) hy2 (by positivity) hm_δ
    have h2 : 2 / (4 / δ) = δ / 2 := by field_simp [hδ_pos.ne']; ring
    linarith
  have hinvf_err : |1 / SM.f (P.P (1 - y / (m k : ℝ))) - 1 / SM.f 0| < η := by
    have h := hδ_spec hzym hdist_y
    rwa [Real.dist_eq, hinvf_val1] at h
  have hP_err : |(m k : ℝ) * P.P (1 - y / (m k : ℝ)) - y / SM.f 0| ≤ 2 * η := by
    rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · simp [P.hP_one, ha]; positivity
    have hlt1 : 1 - y / (m k : ℝ) < 1 := by linarith [div_pos hy_pos hm_pos]
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope P.P hlt1
      (P.hP_cont.mono (Icc_subset_Icc_left hzym.1))
      (fun x hx => (P.hP_deriv_open x ⟨lt_of_le_of_lt hzym.1 hx.1, hx.2⟩).differentiableAt.differentiableWithinAt)
    have hc01 : c ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hzym.1 hc.1, hc.2⟩
    rw [(P.hP_deriv_open c hc01).deriv, P.hP_one, ha, zero_sub] at hslope
    have hden_eq : 1 - (1 - y / (m k : ℝ)) = y / (m k : ℝ) := by ring
    rw [hden_eq, eq_div_iff (div_pos hy_pos hm_pos).ne'] at hslope
    have hP_eq : (m k : ℝ) * P.P (1 - y / (m k : ℝ)) = y * (1 / SM.f (P.P c)) := by
      have hneg_rew : -1 / SM.f (P.P c) * (y / (m k : ℝ)) = -((y / (m k : ℝ)) * (1 / SM.f (P.P c))) := by ring
      have : P.P (1 - y / (m k : ℝ)) = (y / (m k : ℝ)) * (1 / SM.f (P.P c)) := by linarith
      rw [this]; field_simp [hm_pos.ne']
    have hdist_c : dist c 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc.2)]
      have : 1 - c < y / (m k : ℝ) := by linarith [hc.1]
      have h1 : y / (m k : ℝ) ≤ 2 / (4 / δ) := div_le_div₀ (by norm_num) hy2 (by positivity) hm_δ
      have h2 : 2 / (4 / δ) = δ / 2 := by field_simp [hδ_pos.ne']; ring
      linarith
    have hc_err : |1 / SM.f (P.P c) - 1 / SM.f 0| < η := by
      have h := hδ_spec (Ioo_subset_Icc_self hc01) hdist_c
      rwa [Real.dist_eq, hinvf_val1] at h
    rw [hP_eq]
    have hfac : y * (1 / SM.f (P.P c)) - y / SM.f 0 = y * (1 / SM.f (P.P c) - 1 / SM.f 0) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_mul hy2 hc_err.le (abs_nonneg _) zero_le_two
  set Ak := -(m k : ℝ) * P.P (1 - y / (m k : ℝ)) + (1 - s / (m k : ℝ)) / SM.f (P.P (1 - y / (m k : ℝ)))
  set A0 := (1 - y) / SM.f 0
  have hA_err_half : |Ak - A0| ≤ ε / 2 := by
    have hsplit : Ak - A0 = -((m k : ℝ) * P.P (1 - y / (m k : ℝ)) - y / SM.f 0) +
        (1 / SM.f (P.P (1 - y / (m k : ℝ))) - 1 / SM.f 0) -
        (s / (m k : ℝ)) * (1 / SM.f (P.P (1 - y / (m k : ℝ)))) := by dsimp [Ak, A0]; ring
    have hterm3 : |(s / (m k : ℝ)) * (1 / SM.f (P.P (1 - y / (m k : ℝ))))| ≤
        2 / ((m k : ℝ) * fMin SM.toMarket) := by
      have hfc_ge := fMin_le_f SM.toMarket (P.hP_mem _ hzym)
      have hfc_pos : 0 < SM.f (P.P (1 - y / (m k : ℝ))) := lt_of_lt_of_le hfmin_pos hfc_ge
      rw [abs_of_nonneg (mul_nonneg (div_nonneg hs.1 hm_pos.le) (one_div_nonneg.mpr hfc_pos.le))]
      calc (s / (m k : ℝ)) * (1 / SM.f (P.P (1 - y / (m k : ℝ))))
          ≤ (2 / (m k : ℝ)) * (1 / fMin SM.toMarket) :=
            mul_le_mul (div_le_div_of_nonneg_right hs.2 hm_pos.le)
              (one_div_le_one_div_of_le hfmin_pos hfc_ge) (one_div_nonneg.mpr hfc_pos.le) (by positivity)
        _ = 2 / ((m k : ℝ) * fMin SM.toMarket) := by ring
    have hA_err : |Ak - A0| ≤ 3 * η + 2 / ((m k : ℝ) * fMin SM.toMarket) := by
      calc |Ak - A0|
          ≤ |-((m k : ℝ) * P.P (1 - y / (m k : ℝ)) - y / SM.f 0) +
              (1 / SM.f (P.P (1 - y / (m k : ℝ))) - 1 / SM.f 0)| +
            |(s / (m k : ℝ)) * (1 / SM.f (P.P (1 - y / (m k : ℝ))))| := by rw [hsplit]; exact abs_sub _ _
        _ ≤ |-((m k : ℝ) * P.P (1 - y / (m k : ℝ)) - y / SM.f 0)| +
              |1 / SM.f (P.P (1 - y / (m k : ℝ))) - 1 / SM.f 0| +
            |(s / (m k : ℝ)) * (1 / SM.f (P.P (1 - y / (m k : ℝ))))| := by gcongr; exact abs_add_le _ _
        _ ≤ 2 * η + η + 2 / ((m k : ℝ) * fMin SM.toMarket) := by rw [abs_neg]; linarith
        _ = 3 * η + 2 / ((m k : ℝ) * fMin SM.toMarket) := by ring
    have h1 : 3 * η ≤ ε / 4 := by have : η ≤ ε / 12 := min_le_right _ _; linarith
    have h2 : 2 / ((m k : ℝ) * fMin SM.toMarket) ≤ ε / 4 := by
      rw [div_le_iff₀ (mul_pos hm_pos hfmin_pos)]
      have h3 := (div_le_iff₀ (mul_pos hfmin_pos hε)).mp hm_ε
      linarith
    linarith
  obtain ⟨hBk_le1, hB_bd⟩ := mcafee_G_factorB_bound (N := n k - 2) hm6 hlam hs hy
  set Bk := (1 - (1 / (m k : ℝ) - ((m k : ℝ) * y - s) / ((m k : ℝ) ^ 2 * ((m k : ℝ) - 1)))) ^ (n k - 2)
  have hB_err : |Bk - Real.exp (-lam)| ≤ ε * fMin SM.toMarket / 12 := hB_bd.trans hpow_k.le
  have hA0_bd : |A0| ≤ 1 / fMin SM.toMarket := by
    have h1y : |1 - y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hy.1, hy2]
    have hf0_ge : fMin SM.toMarket ≤ SM.f 0 :=
      fMin_le_f SM.toMarket (by rw [ha]; exact left_mem_Icc.mpr zero_le_one)
    dsimp [A0]; rw [abs_div, abs_of_pos hf0_pos]
    calc |1 - y| / SM.f 0 ≤ 1 / SM.f 0 := div_le_div_of_nonneg_right h1y hf0_pos.le
      _ ≤ 1 / fMin SM.toMarket := one_div_le_one_div_of_le hfmin_pos hf0_ge
  have hG_split : Ak * Bk - A0 * Real.exp (-lam) = (Ak - A0) * Bk + A0 * (Bk - Real.exp (-lam)) := by ring
  change |Ak * Bk - A0 * Real.exp (-lam)| ≤ ε
  calc |Ak * Bk - A0 * Real.exp (-lam)|
      ≤ |(Ak - A0) * Bk| + |A0 * (Bk - Real.exp (-lam))| := by rw [hG_split]; exact abs_add_le _ _
    _ = |Ak - A0| * |Bk| + |A0| * |Bk - Real.exp (-lam)| := by rw [abs_mul, abs_mul]
    _ ≤ (ε / 2) * 1 + (1 / fMin SM.toMarket) * (ε * fMin SM.toMarket / 12) := by
        exact add_le_add (mul_le_mul hA_err_half hBk_le1 (abs_nonneg _) (by positivity))
          (mul_le_mul hA0_bd hB_err (abs_nonneg _) (by positivity))
    _ ≤ ε := by
        have : (1 / fMin SM.toMarket) * (ε * fMin SM.toMarket / 12) = ε / 12 := by
          field_simp [hfmin_pos.ne']
        linarith

/-- Continuity / integrability of `s ↦ ∫_0^s G(m, n, s, y) dy` on `[0, 2]` for `m ≥ 3, n ≥ 2`. -/
private lemma mcafee_G_inner_integrable (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    {mk nk : ℕ} (hmk3 : (3 : ℝ) ≤ (mk : ℝ)) (hnk2 : 2 ≤ nk) :
    IntervalIntegrable (fun s : ℝ => ∫ y in (0 : ℝ)..s,
      (-(mk : ℝ) * P.P (1 - y / (mk : ℝ)) +
        (1 - s / (mk : ℝ)) / SM.f (P.P (1 - y / (mk : ℝ)))) *
      (1 - (1 / (mk : ℝ) - ((mk : ℝ) * y - s) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1)))) ^ (nk - 2))
      volume 0 2 := by
  have hm_pos : (0 : ℝ) < (mk : ℝ) := by linarith
  let a_y : ℝ → ℝ := fun y => 1 - 1 / (mk : ℝ) + ((mk : ℝ) * y) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1))
  let b_c : ℝ := -1 / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1))
  have hmap2 : ∀ y ∈ Icc (0 : ℝ) 2, 1 - y / (mk : ℝ) ∈ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨by have : y / (mk : ℝ) ≤ 2 / 3 := div_le_div₀ (by norm_num) hy.2 (by norm_num) hmk3; linarith,
     by linarith [div_nonneg hy.1 hm_pos.le]⟩
  have hP_c2 := P.hP_cont.comp (continuousOn_const.sub (continuousOn_id.div_const _)) hmap2
  have hinvf_c2 : ContinuousOn (fun y => 1 / SM.f (P.P (1 - y / (mk : ℝ)))) (Icc 0 2) :=
    continuousOn_const.div (SM.hf_cont.comp hP_c2 fun y hy => P.hP_mem _ (hmap2 y hy))
      fun y hy => (SM.hf_pos _ (P.hP_mem _ (hmap2 y hy))).ne'
  have ha_c2 : ContinuousOn a_y (Icc 0 2) :=
    continuousOn_const.add ((continuousOn_const.mul continuousOn_id).div_const _)
  have hprim : ∀ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 2) → ContinuousOn (fun s => ∫ y in (0 : ℝ)..s, φ y) (Icc 0 2) := by
    intro φ hφ
    have hφ_int : IntervalIntegrable φ volume 0 2 := hφ.intervalIntegrable_of_Icc zero_le_two
    have h := intervalIntegral.continuousOn_primitive_interval' hφ_int
      (by rw [uIcc_of_le zero_le_two]; exact left_mem_Icc.mpr zero_le_two)
    rwa [uIcc_of_le zero_le_two] at h
  have hdecomp : EqOn (fun s : ℝ => ∫ y in (0 : ℝ)..s,
      (-(mk : ℝ) * P.P (1 - y / (mk : ℝ)) +
        (1 - s / (mk : ℝ)) / SM.f (P.P (1 - y / (mk : ℝ)))) *
      (1 - (1 / (mk : ℝ) - ((mk : ℝ) * y - s) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1)))) ^ (nk - 2))
      (fun s => ∑ j ∈ Finset.range (nk - 1),
        ((nk - 2).choose j : ℝ) * (b_c * s) ^ j *
          ((∫ y in (0 : ℝ)..s, (-(mk : ℝ) * P.P (1 - y / (mk : ℝ))) * a_y y ^ (nk - 2 - j)) +
            (1 - s / (mk : ℝ)) * ∫ y in (0 : ℝ)..s, (1 / SM.f (P.P (1 - y / (mk : ℝ)))) * a_y y ^ (nk - 2 - j)))
      (Icc 0 2) := by
    intro s hs
    have hpow_exp : ∀ y : ℝ,
        (1 - (1 / (mk : ℝ) - ((mk : ℝ) * y - s) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1)))) ^ (nk - 2) =
        ∑ j ∈ Finset.range (nk - 1), ((nk - 2).choose j : ℝ) * (b_c * s) ^ j * a_y y ^ (nk - 2 - j) := by
      intro y
      have h1 : 1 - (1 / (mk : ℝ) - ((mk : ℝ) * y - s) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1))) =
          b_c * s + a_y y := by dsimp [b_c, a_y]; ring
      have hn1 : nk - 2 + 1 = nk - 1 := by omega
      rw [h1, add_pow, hn1]; apply Finset.sum_congr rfl; intro j _; ring
    have hterm_i : ∀ j ∈ Finset.range (nk - 1),
        IntervalIntegrable (fun y => (-(mk : ℝ) * P.P (1 - y / (mk : ℝ)) +
          (1 - s / (mk : ℝ)) * (1 / SM.f (P.P (1 - y / (mk : ℝ))))) *
          (((nk - 2).choose j : ℝ) * (b_c * s) ^ j * a_y y ^ (nk - 2 - j))) volume 0 s := fun j _ =>
      ((((continuousOn_const.mul hP_c2).add (continuousOn_const.mul hinvf_c2)).mul
        (continuousOn_const.mul (ha_c2.pow _))).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hcongr : ∫ y in (0 : ℝ)..s,
          (-(mk : ℝ) * P.P (1 - y / (mk : ℝ)) +
            (1 - s / (mk : ℝ)) / SM.f (P.P (1 - y / (mk : ℝ)))) *
          (1 - (1 / (mk : ℝ) - ((mk : ℝ) * y - s) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1)))) ^ (nk - 2) =
        ∫ y in (0 : ℝ)..s, ∑ j ∈ Finset.range (nk - 1),
          (-(mk : ℝ) * P.P (1 - y / (mk : ℝ)) +
            (1 - s / (mk : ℝ)) * (1 / SM.f (P.P (1 - y / (mk : ℝ))))) *
          (((nk - 2).choose j : ℝ) * (b_c * s) ^ j * a_y y ^ (nk - 2 - j)) := by
      apply intervalIntegral.integral_congr; intro y _
      dsimp only; rw [hpow_exp y, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    dsimp only
    rw [hcongr, intervalIntegral_finset_sum _ _ hterm_i]
    apply Finset.sum_congr rfl; intro j _
    have hi1 : IntervalIntegrable (fun y => (-(mk : ℝ) * P.P (1 - y / (mk : ℝ))) * a_y y ^ (nk - 2 - j)) volume 0 s :=
      (((continuousOn_const.mul hP_c2).mul (ha_c2.pow _)).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    have hi2 : IntervalIntegrable (fun y => (1 / SM.f (P.P (1 - y / (mk : ℝ)))) * a_y y ^ (nk - 2 - j)) volume 0 s :=
      ((hinvf_c2.mul (ha_c2.pow _)).mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 (hi2.const_mul _),
        ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr; intro y _; ring
  have hcont_sum : ContinuousOn (fun s : ℝ => ∫ y in (0 : ℝ)..s,
      (-(mk : ℝ) * P.P (1 - y / (mk : ℝ)) +
        (1 - s / (mk : ℝ)) / SM.f (P.P (1 - y / (mk : ℝ)))) *
      (1 - (1 / (mk : ℝ) - ((mk : ℝ) * y - s) / ((mk : ℝ) ^ 2 * ((mk : ℝ) - 1)))) ^ (nk - 2)) (Icc 0 2) := by
    refine ContinuousOn.congr ?_ hdecomp
    refine continuousOn_finset_sum' (Finset.range (nk - 1))
      (fun j s => ((nk - 2).choose j : ℝ) * (b_c * s) ^ j *
        ((∫ y in (0 : ℝ)..s, (-(mk : ℝ) * P.P (1 - y / (mk : ℝ))) * a_y y ^ (nk - 2 - j)) +
          (1 - s / (mk : ℝ)) * ∫ y in (0 : ℝ)..s, (1 / SM.f (P.P (1 - y / (mk : ℝ)))) * a_y y ^ (nk - 2 - j)))
      fun j _ => ?_
    exact (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).pow j)).mul
      ((hprim _ ((continuousOn_const.mul hP_c2).mul (ha_c2.pow _))).add
        ((continuousOn_const.sub (continuousOn_id.div_const _)).mul
          (hprim _ (hinvf_c2.mul (ha_c2.pow _)))))
  exact hcont_sum.intervalIntegrable_of_Icc zero_le_two

/-- Exact double-integral evaluation `∫_0^2 ∫_0^s ((1 - y)/f₀) e^{-λ} dy ds = 2 e^{-λ} / (3 f₀)`. -/
private lemma mcafee_target_double_integral (f0 lam : ℝ) :
    ∫ s in (0 : ℝ)..2, ∫ y in (0 : ℝ)..s, ((1 - y) / f0) * Real.exp (-lam) =
      2 * Real.exp (-lam) / (3 * f0) := by
  have hinner : ∀ s : ℝ, ∫ y in (0 : ℝ)..s, ((1 - y) / f0) * Real.exp (-lam) =
      (s - s ^ 2 / 2) * (Real.exp (-lam) / f0) := fun s => by
    have hd : ∀ y ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ => (x - x ^ 2 / 2) * (Real.exp (-lam) / f0))
          (((1 - y) / f0) * Real.exp (-lam)) y := fun y _ => by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
      have hsub : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - y) y := by
        have h := (hasDerivAt_id y).sub (hsq.div_const 2)
        have heq : (1 : ℝ) - 2 * y / 2 = 1 - y := by ring
        rwa [heq] at h
      have hmul := hsub.mul_const (Real.exp (-lam) / f0)
      have heq : (1 - y) * (Real.exp (-lam) / f0) = ((1 - y) / f0) * Real.exp (-lam) := by ring
      rwa [heq] at hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((((continuous_const.sub continuous_id).div_const _).mul continuous_const).intervalIntegrable _ _)]
    ring
  simp_rw [hinner]
  have hd2 : ∀ s ∈ uIcc (0 : ℝ) 2,
      HasDerivAt (fun x : ℝ => (x ^ 2 / 2 - x ^ 3 / 6) * (Real.exp (-lam) / f0))
        ((s - s ^ 2 / 2) * (Real.exp (-lam) / f0)) s := fun s _ => by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    have hcu : HasDerivAt (fun x : ℝ => x ^ 3) (3 * s ^ 2) s := by simpa using hasDerivAt_pow 3 s
    have hsub : HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 3 / 6) (s - s ^ 2 / 2) s := by
      have h := (hsq.div_const 2).sub (hcu.div_const 6)
      have heq : 2 * s / 2 - 3 * s ^ 2 / 6 = s - s ^ 2 / 2 := by ring
      rwa [heq] at h
    exact hsub.mul_const (Real.exp (-lam) / f0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
    (((continuous_id.sub ((continuous_id.pow 2).div_const 2)).mul continuous_const).intervalIntegrable _ _)]
  ring

/-- Generic uniform bound on double integral difference over the triangle `0 ≤ y ≤ s ≤ 2`. -/
private lemma abs_double_integral_sub_le {f g : ℝ → ℝ → ℝ} {δ : ℝ}
    (hf_s : IntervalIntegrable (fun s => ∫ y in (0 : ℝ)..s, f s y) volume 0 2)
    (hg_s : IntervalIntegrable (fun s => ∫ y in (0 : ℝ)..s, g s y) volume 0 2)
    (hf_y : ∀ s ∈ Icc (0 : ℝ) 2, IntervalIntegrable (f s) volume 0 s)
    (hg_y : ∀ s ∈ Icc (0 : ℝ) 2, IntervalIntegrable (g s) volume 0 s)
    (hbd : ∀ s ∈ Icc (0 : ℝ) 2, ∀ y ∈ Icc (0 : ℝ) s, |f s y - g s y| ≤ δ) :
    |(∫ s in (0 : ℝ)..2, ∫ y in (0 : ℝ)..s, f s y) -
      (∫ s in (0 : ℝ)..2, ∫ y in (0 : ℝ)..s, g s y)| ≤ 2 * δ := by
  rw [← intervalIntegral.integral_sub hf_s hg_s]
  calc |∫ s in (0 : ℝ)..2, ((∫ y in (0 : ℝ)..s, f s y) - ∫ y in (0 : ℝ)..s, g s y)|
      ≤ ∫ s in (0 : ℝ)..2, |(∫ y in (0 : ℝ)..s, f s y) - ∫ y in (0 : ℝ)..s, g s y| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_two
    _ ≤ ∫ s in (0 : ℝ)..2, (s * δ) := by
        apply intervalIntegral.integral_mono_on zero_le_two
          (hf_s.sub hg_s).abs ((continuous_id.mul continuous_const).intervalIntegrable _ _)
        intro s hs
        rw [← intervalIntegral.integral_sub (hf_y s hs) (hg_y s hs)]
        calc |∫ y in (0 : ℝ)..s, (f s y - g s y)|
            ≤ ∫ y in (0 : ℝ)..s, |f s y - g s y| :=
              intervalIntegral.abs_integral_le_integral_abs hs.1
          _ ≤ ∫ _ in (0 : ℝ)..s, δ :=
              intervalIntegral.integral_mono_on hs.1
                ((hf_y s hs).sub (hg_y s hs)).abs intervalIntegrable_const (fun y hy => hbd s hs y hy)
          _ = s * δ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ = 2 * δ := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 2, HasDerivAt (fun x : ℝ => x ^ 2 / 2 * δ) (s * δ) s := fun s _ => by
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          have h1 := (hsq.div_const 2).mul_const δ
          have heq : 2 * s / 2 * δ = s * δ := by ring
          rwa [heq] at h1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.mul continuous_const).intervalIntegrable _ _)]
        ring

/-- Double-integral convergence for `mcafee_lower_bound_limit`. -/
private lemma mcafee_G_double_integral_tendsto (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k)
    {lam : ℝ} (hlam : 0 < lam)
    (hm_top : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun k => ∫ s in (0 : ℝ)..2, ∫ y in (0 : ℝ)..s,
      (-(m k : ℝ) * P.P (1 - y / (m k : ℝ)) +
        (1 - s / (m k : ℝ)) / SM.f (P.P (1 - y / (m k : ℝ)))) *
      (1 - (1 / (m k : ℝ) - ((m k : ℝ) * y - s) / ((m k : ℝ) ^ 2 * ((m k : ℝ) - 1)))) ^ (n k - 2))
      atTop (𝓝 (2 * Real.exp (-lam) / (3 * SM.f 0))) := by
  have hunif := mcafee_G_unif_tendsto SM P ha hm2 hn2 hlam hm_top hratio
  rw [← mcafee_target_double_integral (SM.f 0) lam]
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((hunif (ε / 4) (by positivity)).and (hm_top.eventually (Filter.eventually_ge_atTop (3 : ℝ))))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hunif_k, hmk3⟩ := hK k hk
  have hm_pos : (0 : ℝ) < (m k : ℝ) := by linarith
  let Gk : ℝ → ℝ → ℝ := fun s y =>
    (-(m k : ℝ) * P.P (1 - y / (m k : ℝ)) +
      (1 - s / (m k : ℝ)) / SM.f (P.P (1 - y / (m k : ℝ)))) *
    (1 - (1 / (m k : ℝ) - ((m k : ℝ) * y - s) / ((m k : ℝ) ^ 2 * ((m k : ℝ) - 1)))) ^ (n k - 2)
  let T : ℝ → ℝ → ℝ := fun _ y => ((1 - y) / SM.f 0) * Real.exp (-lam)
  have hGk_y_int : ∀ s ∈ Icc (0 : ℝ) 2, IntervalIntegrable (Gk s) volume 0 s := fun s hs => by
    have hmap : ∀ y ∈ Icc (0 : ℝ) s, 1 - y / (m k : ℝ) ∈ Icc (0 : ℝ) 1 := fun y hy =>
      ⟨by have : y / (m k : ℝ) ≤ 2 / 3 := div_le_div₀ (by norm_num) (hy.2.trans hs.2) (by norm_num) hmk3; linarith,
       by linarith [div_nonneg hy.1 hm_pos.le]⟩
    have hP_c := P.hP_cont.comp (continuousOn_const.sub (continuousOn_id.div_const _)) hmap
    have hf_c := SM.hf_cont.comp hP_c fun y hy => P.hP_mem _ (hmap y hy)
    have hcont : ContinuousOn (Gk s) (Icc 0 s) :=
      ((continuousOn_const.mul hP_c).add
        (continuousOn_const.div hf_c fun y hy => (SM.hf_pos _ (P.hP_mem _ (hmap y hy))).ne')).mul
        ((continuousOn_const.sub (continuousOn_const.sub
          (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).div_const _))).pow _)
    exact hcont.intervalIntegrable_of_Icc hs.1
  have hT_y_int : ∀ s ∈ Icc (0 : ℝ) 2, IntervalIntegrable (T s) volume 0 s := fun s _ =>
    (((continuous_const.sub continuous_id).div_const _).mul continuous_const).intervalIntegrable _ _
  have hGk_s_int : IntervalIntegrable (fun s => ∫ y in (0 : ℝ)..s, Gk s y) volume 0 2 :=
    mcafee_G_inner_integrable SM P hmk3 (hn2 k)
  have hT_s_int : IntervalIntegrable (fun s => ∫ y in (0 : ℝ)..s, T s y) volume 0 2 := by
    have hT0 : IntervalIntegrable (fun y : ℝ => ((1 - y) / SM.f 0) * Real.exp (-lam)) volume 0 2 :=
      (((continuous_const.sub continuous_id).div_const _).mul continuous_const).intervalIntegrable 0 2
    have hprim := intervalIntegral.continuousOn_primitive_interval' hT0
      (by rw [uIcc_of_le zero_le_two]; exact left_mem_Icc.mpr zero_le_two)
    rw [uIcc_of_le zero_le_two] at hprim
    exact hprim.intervalIntegrable_of_Icc zero_le_two
  rw [Real.dist_eq]
  exact (abs_double_integral_sub_le hGk_s_int hT_s_int hGk_y_int hT_y_int hunif_k).trans_lt (by linarith)

/-- **Matching Cubic Lower Bound (`mcafee_lower_bound_limit`)**:
Along `m_k, n_k → ∞` with `n_k / m_k → λ > 0` on an uncovered market (`a = 0`), the pure reserve
increase inducing `t0(k) = 1/m_k - 2/m_k²` is realizable as an `SPA(r₁)` with an explicit `IsSR`
continuation and earns `m_k³ * (R^S(t0(k)) - R*(0)) → (2 * λ² * exp(-λ)) / (3 * f(0))`. -/
theorem mcafee_lower_bound_limit (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k)
    {lam : ℝ} (hlam : 0 < lam)
    (hm_top : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam)) :
    (∀ᶠ k in atTop,
      (m k : ℝ) ^ 3 * (reserveIncreaseRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket P.P 0
          (1 / (m k : ℝ) - 2 / (m k : ℝ) ^ 2) -
        baselineRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket P.P) ≤
      (m k : ℝ) ^ 3 * epsHier (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket 0 le_rfl zero_lt_one) ∧
    Tendsto (fun k =>
      (m k : ℝ) ^ 3 * (reserveIncreaseRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket P.P 0
          (1 / (m k : ℝ) - 2 / (m k : ℝ) ^ 2) -
        baselineRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket P.P))
      atTop (𝓝 ((2 * lam ^ 2 * Real.exp (-lam)) / (3 * SM.f 0))) := by
  -- Part 1: Realizability `reserveIncreaseRev - baselineRev ≤ epsHier` for all `m k ≥ 3`
  have hreal : ∀ᶠ k in atTop,
      (m k : ℝ) ^ 3 * (reserveIncreaseRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket P.P 0
          (1 / (m k : ℝ) - 2 / (m k : ℝ) ^ 2) -
        baselineRev (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket P.P) ≤
      (m k : ℝ) ^ 3 * epsHier (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket 0 le_rfl zero_lt_one := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (3 : ℝ))] with k hmk
    let Mk := (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket
    let Pk := P.withMN (m k) (n k) (hm2 k) (hn2 k)
    have hm_pos : (0 : ℝ) < (m k : ℝ) := Mk.m_pos_real
    set t0 := 1 / (m k : ℝ) - 2 / (m k : ℝ) ^ 2
    have hmt0_oo : (m k : ℝ) * t0 ∈ Ioo (0 : ℝ) 1 := by
      have heq : (m k : ℝ) * t0 = 1 - 2 / (m k : ℝ) := by dsimp [t0]; field_simp [hm_pos.ne']
      rw [heq]; refine ⟨?_, by linarith [div_pos two_pos hm_pos]⟩
      rw [sub_pos, div_lt_one hm_pos]; linarith
    set w := P.P ((m k : ℝ) * t0)
    have hw_oo : w ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · rw [← ha, ← P.hP_one]
        exact P.hP_strictAnti (Ioo_subset_Icc_self hmt0_oo) (right_mem_Icc.mpr zero_le_one) hmt0_oo.2
      · rw [← P.hP_zero]
        exact P.hP_strictAnti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hmt0_oo) hmt0_oo.1
    have hw_lo : max (0 : ℝ) Mk.a < w := by rw [show Mk.a = 0 from ha, max_self]; exact hw_oo.1
    obtain ⟨r₁, hr10, hr11, _, _, hSR, hrev⟩ :=
      reserve_increase_realization Mk Pk le_rfl zero_lt_one hw_lo hw_oo.2
    have ht0_F : (1 - Mk.F w) / (Mk.m : ℝ) = t0 := by
      change (1 - SM.F (P.P ((m k : ℝ) * t0))) / (m k : ℝ) = t0
      rw [P.hP_right _ (Ioo_subset_Icc_self hmt0_oo)]; field_simp [hm_pos.ne']; ring
    have hqρ0 : qRhoM Mk 0 = 1 / (m k : ℝ) := qRhoM_zero_of_a_zero Mk ha
    have hρstar0 : Mk.rhoStar = 0 := by unfold Market.rhoStar; simp [show Mk.a = 0 from ha]
    have hrev_eq : sellerRev Mk (SPA r₁ hr10 hr11) (cutoffGtVisit Mk w) 0 =
        reserveIncreaseRev Mk P.P 0 t0 := by
      rw [hrev, ht0_F, hqρ0]; unfold reserveIncreaseRev
      have h1 : (Mk.m : ℝ) * (1 / (m k : ℝ)) = 1 := mul_one_div_cancel hm_pos.ne'
      rw [h1]; rfl
    have hbase_eq : sellerRev Mk (SPA 0 le_rfl zero_le_one) (uniformVisit Mk) 0 =
        baselineRev Mk P.P := by
      rw [int_sellerRev_symmetric_SPA Mk Pk 0 le_rfl zero_lt_one]
      unfold baselineRev; rw [hρstar0]
      have hq0 : (1 - Mk.F (max 0 Mk.a)) / (Mk.m : ℝ) = 1 / (Mk.m : ℝ) := hqρ0
      rw [hq0]; rfl
    have hsub : {g : ℝ | ∃ (mech : HierarchicalMech) (θ : VisitStrategy Mk),
        IsSR Mk (unilateralProfile Mk mech 0 le_rfl zero_le_one) θ ∧
        g = sellerRev Mk mech θ 0 - sellerRev Mk (SPA 0 le_rfl zero_le_one) (uniformVisit Mk) 0} ⊆
        {g : ℝ | ∃ D : BICDeviation Mk 0,
          g = pathRev Mk Pk.P 0 D.q0 D.t0 D.ell D.t -
              pathRev Mk Pk.P 0 (qRhoM Mk 0) (qRhoM Mk 0) 0 id} := by
      rintro g ⟨mech, θ, hSR', rfl⟩
      exact ⟨bicDeviation_of_isSR Mk 0 le_rfl zero_lt_one mech θ hSR', by
        rw [bicDeviation_of_isSR_rev Mk Pk 0 le_rfl zero_lt_one mech θ hSR',
            int_sellerRev_symmetric_SPA Mk Pk 0 le_rfl zero_lt_one]; rfl⟩
    have hle : reserveIncreaseRev Mk P.P 0 t0 - baselineRev Mk P.P ≤ epsHier Mk 0 le_rfl zero_lt_one := by
      apply le_csSup ((epsBIC_bddAbove Mk Pk le_rfl zero_lt_one).mono hsub)
      exact ⟨SPA r₁ hr10 hr11, cutoffGtVisit Mk w, hSR, by rw [hrev_eq, hbase_eq]⟩
    exact mul_le_mul_of_nonneg_left hle (pow_nonneg hm_pos.le 3)
  -- Part 2: Exact limit `(2 * λ² * exp(-λ)) / (3 * f(0))`
  have hcoef_lim : Tendsto (fun k => ((n k : ℝ) * ((n k : ℝ) - 1)) / ((m k : ℝ) * ((m k : ℝ) - 1)))
      atTop (𝓝 (lam ^ 2)) := by
    have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_top
    have h1 : Tendsto (fun k => ((n k : ℝ) / (m k : ℝ)) * (((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)) /
        (1 - 1 / (m k : ℝ)))) atTop (𝓝 (lam * ((lam - 0) / (1 - 0)))) :=
      hratio.mul ((hratio.sub hinv).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv) (by norm_num))
    have hval : lam * ((lam - 0) / (1 - 0)) = lam ^ 2 := by ring
    rw [hval] at h1
    refine h1.congr fun k => ?_
    have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
    have hm1_ne : (m k : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by have := hm2 k; omega : m k ≠ 1))
    field_simp [hm_ne, hm1_ne]
  have hdouble_lim := mcafee_G_double_integral_tendsto SM P ha hm2 hn2 hlam hm_top hratio
  refine ⟨hreal, ?_⟩
  have hprod := hcoef_lim.mul hdouble_lim
  have hlim_eq : lam ^ 2 * (2 * Real.exp (-lam) / (3 * SM.f 0)) =
      (2 * lam ^ 2 * Real.exp (-lam)) / (3 * SM.f 0) := by ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop (3 : ℝ))] with k hmk
  have hm3 : 3 ≤ m k := by exact_mod_cast hmk
  exact (reserveIncreaseRev_sub_baseline_eq_double_integral
    (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket (P.withMN (m k) (n k) (hm2 k) (hn2 k)) ha hm3).symm

/-! #### 4.5 Theorem `thm_mcafee_limit` (McAfee / Peters--Severinov Competitive Limit) -/

/-- **Part (i) of `thm_mcafee_limit` (Covered Market `a > 0`)**:
For every `m ≥ max 2 (max (mCurv SM) (mCov SM))` and every `n ≥ 2`, `SPA(ρ*)^m` is an exact
equilibrium against BOTH hierarchical mechanisms AND arbitrary anonymous BIC mechanisms, with
`m_k * ρ*(m_k, n_k) → λ * a` and `ρ*(m_k, n_k) → 0` along `m_k, n_k → ∞, n_k / m_k → λ > 0`. -/
theorem thm_mcafee_limit_covered (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : 0 < SM.a) :
    (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n),
      mCurv SM ≤ m → mCov SM ≤ m →
      let M' := (SM.withMN m n hm hn).toMarket
      let P' := P.withMN m n hm hn
      (∀ (mech : HierarchicalMech) (θ : VisitStrategy M'),
        IsSR M' (unilateralProfile M' mech M'.rhoStar M'.rhoStar_nonneg (int_rhoStar_lt_one M').le) θ →
        sellerRev M' mech θ 0 ≤
          sellerRev M' (SPA M'.rhoStar M'.rhoStar_nonneg (int_rhoStar_lt_one M').le) (uniformVisit M') 0) ∧
      (∀ {q0 t0 ell : ℝ} {t : ℝ → ℝ},
        0 ≤ t0 → t0 ≤ 1 → t0 + ((m : ℝ) - 1) * q0 = 1 → 0 ≤ ell →
        MonotoneOn t (Icc 0 q0) → (∀ q ∈ Icc (0 : ℝ) q0, 0 ≤ t q ∧ t q ≤ t0) →
        BorderFeasible M' q0 t →
        (n : ℝ) * SM.a * (excessSupply M' t q0 + cm_convexityGap n q0 t0) ≤ ell →
        pathRev M' P'.P M'.rhoStar q0 t0 ell t ≤ baselineRev M' P'.P)) ∧
    (∀ {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k) {lam : ℝ} (_hlam : 0 < lam),
      Tendsto (fun k => (m k : ℝ)) atTop atTop →
      Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam) →
      Tendsto (fun k => (m k : ℝ) * (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
        atTop (𝓝 (lam * SM.a)) ∧
      Tendsto (fun k => (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
        atTop (𝓝 0)) := by
  constructor
  · intro m n hm hn hmc hmv
    let M' := (SM.withMN m n hm hn).toMarket
    let P' := P.withMN m n hm hn
    have hpsi_mono : MonotoneOn M'.psi (Icc M'.a 1) :=
      smooth_psi_monotoneOn_of_ge_mCurv SM hm hn hmc
    have hpsi_a : 0 ≤ M'.psi M'.a := by
      rw [psi_a_nonneg_iff M']
      have hceil : 1 / (SM.a * SM.f SM.a) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hmv)
      have hpos : 0 < SM.a * SM.f SM.a :=
        mul_pos ha (SM.hf_pos SM.a (left_mem_Icc.mpr SM.ha1.le))
      have hm_pos : (0 : ℝ) < (m : ℝ) := M'.m_pos_real
      change 1 / (m : ℝ) ≤ SM.a * SM.f SM.a
      rw [div_le_iff₀ hm_pos]
      have h2 := (div_le_iff₀ hpos).mp hceil
      linarith
    refine ⟨fun mech θ hSR => end_to_end_theorem2_covered_markets M' ha hpsi_mono hpsi_a mech θ hSR,
            fun ht0_0 ht0_1 hq0 hell ht_m ht_b hbord hrent =>
              remark1_arbitrary_bic_deviations M' ha P' hpsi_mono hpsi_a
                ht0_0 ht0_1 hq0 hell ht_m ht_b hbord hrent⟩
  · intro m n hm2 hn2 lam _hlam hm_top hratio
    have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_top
    have hnum : Tendsto (fun k => ((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)) * SM.a) atTop (𝓝 (lam * SM.a)) := by
      simpa using (hratio.sub hinv).mul tendsto_const_nhds
    have hden : Tendsto (fun k => (1 - 1 / (m k : ℝ)) ^ 2 +
        ((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)) * (1 / (m k : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k => (1 - 1 / (m k : ℝ)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 2
      have h2 : Tendsto (fun k => ((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)) * (1 / (m k : ℝ)))
          atTop (𝓝 ((lam - 0) * 0)) := (hratio.sub hinv).mul hinv
      simpa using h1.add h2
    have hm_rho : Tendsto (fun k => (m k : ℝ) * (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
        atTop (𝓝 (lam * SM.a)) := by
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr fun k => ?_
      unfold Market.rhoStar
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
      change (((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)) * SM.a) /
          ((1 - 1 / (m k : ℝ)) ^ 2 + ((n k : ℝ) / (m k : ℝ) - 1 / (m k : ℝ)) * (1 / (m k : ℝ))) =
        (m k : ℝ) * (((n k : ℝ) - 1) * SM.a / (((m k : ℝ) - 1) ^ 2 + ((n k : ℝ) - 1)))
      field_simp [hm_ne]
    have hrho0 : Tendsto (fun k => (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
        atTop (𝓝 0) := by
      have h := hm_rho.mul hinv
      rw [mul_zero] at h
      refine h.congr fun k => ?_
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
      field_simp [hm_ne]
    exact ⟨hm_rho, hrho0⟩

/-- **Part (ii) of `thm_mcafee_limit` (Uncovered Market `a = 0`)**:
Exact cubic `Θ(m⁻³)` BIC rate and positive baseline revenue limit along `m_k, n_k → ∞, n_k / m_k → λ > 0`. -/
theorem thm_mcafee_limit_uncovered (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : SM.a = 0) {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k)
    {lam : ℝ} (hlam : 0 < lam)
    (hm_top : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hratio : Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam)) :
    let Mseq := fun k => (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket
    let Pseq := fun k => P.withMN (m k) (n k) (hm2 k) (hn2 k)
    (2 * lam ^ 2 * Real.exp (-lam)) / (3 * SM.f 0) ≤
      Filter.liminf (fun k => (m k : ℝ) ^ 3 * epsHier (Mseq k) 0 le_rfl zero_lt_one) atTop ∧
    Filter.liminf (fun k => (m k : ℝ) ^ 3 * epsHier (Mseq k) 0 le_rfl zero_lt_one) atTop ≤
      Filter.limsup (fun k => (m k : ℝ) ^ 3 * epsBIC (Mseq k) (Pseq k) 0) atTop ∧
    Filter.limsup (fun k => (m k : ℝ) ^ 3 * epsBIC (Mseq k) (Pseq k) 0) atTop ≤
      mcafeeConst SM.toMarket * lam ^ 2 * Real.exp (-lam) ∧
    0 < lam ^ 2 * ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z) ∧
    Tendsto (fun k => sellerRev (Mseq k) (SPA 0 le_rfl zero_le_one) (uniformVisit _) 0)
      atTop (𝓝 (lam ^ 2 * ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z))) := by
  intro Mseq Pseq
  -- Upper envelope sequence from `mcafee_bic_master_rate`
  let U : ℕ → ℝ := fun k =>
    mcafeeConst SM.toMarket * (((n k : ℝ) * ((n k : ℝ) - 1)) / (m k : ℝ) ^ 2) *
      (Mseq k).A (vStar (Mseq k)) ^ (n k - 2)
  have hA_lim : Tendsto (fun k => (Mseq k).A (vStar (Mseq k)) ^ (n k - 2)) atTop (𝓝 (Real.exp (-lam))) := by
    have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_top
    have hn_sub_div : Tendsto (fun k => ((n k - 2 : ℕ) : ℝ) / (m k : ℝ)) atTop (𝓝 lam) := by
      have hsub : Tendsto (fun k => (n k : ℝ) / (m k : ℝ) - 2 * (1 / (m k : ℝ))) atTop (𝓝 (lam - 2 * 0)) :=
        hratio.sub (hinv.const_mul 2)
      rw [mul_zero, sub_zero] at hsub
      refine hsub.congr fun k => ?_
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
      rw [Nat.cast_sub (hn2 k), Nat.cast_ofNat]; field_simp [hm_ne]
    set α := fMax SM.toMarket / fMin SM.toMarket
    have hα_pos : 0 < α := div_pos (fMax_pos SM.toMarket) (fMin_pos SM.toMarket)
    have herr_lim : Tendsto (fun k =>
        |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| +
        (α + 1) * (((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam|) atTop (𝓝 0) := by
        simpa [sub_self, abs_zero] using (hn_sub_div.sub (tendsto_const_nhds (x := lam))).abs
      have h2 : Tendsto (fun k => ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) atTop (𝓝 0) := by
        have h := hn_sub_div.mul hinv; rw [mul_zero] at h; refine h.congr fun k => ?_; ring
      simpa using h1.add (h2.const_mul (α + 1))
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    have hev_m : ∀ᶠ k in atTop, max 2 ((mCurv SM : ℝ)) ≤ (m k : ℝ) :=
      hm_top.eventually (Filter.eventually_ge_atTop _)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_m.and (herr_lim.eventually (Iio_mem_nhds hε)))
    refine ⟨K, fun k hk => ?_⟩
    obtain ⟨hmk, herr_k⟩ := hK k hk
    have hmc : mCurv SM ≤ m k := by exact_mod_cast (le_max_right (2 : ℝ) _).trans hmk
    have hpsi_mono : MonotoneOn (Mseq k).psi (Icc 0 1) := by
      have h := smooth_psi_monotoneOn_of_ge_mCurv SM (hm2 k) (hn2 k) hmc; rwa [ha] at h
    obtain ⟨hq_ioo, h1q, _, _, _, _⟩ := qStarM_spec (Mseq k) (Pseq k) ha hpsi_mono
    have hδ_bd := mcafee_delta_m_bound SM P ha (hm2 k) (hn2 k) hmc
    have hm_pos : (0 : ℝ) < (m k : ℝ) := (Mseq k).m_pos_real
    have hq_le : qStarM (Mseq k) ≤ 1 / (m k : ℝ) := hq_ioo.2.le
    have hq_half : qStarM (Mseq k) ≤ 1 / 2 :=
      hq_le.trans (one_div_le_one_div_of_le two_pos (by exact_mod_cast hm2 k))
    have hpow := abs_one_sub_pow_sub_exp_le (N := n k - 2) (c := lam) hq_ioo.1.le hq_half hlam.le
    rw [h1q] at hpow
    rw [Real.dist_eq]
    have ht1 : |((n k - 2 : ℕ) : ℝ) * qStarM (Mseq k) - lam| ≤
        |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + α * (((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2) := by
      have hsp : ((n k - 2 : ℕ) : ℝ) * qStarM (Mseq k) - lam =
          (((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam) - ((n k - 2 : ℕ) : ℝ) * (1 / (m k : ℝ) - qStarM (Mseq k)) := by ring
      rw [hsp]
      calc |(((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam) - ((n k - 2 : ℕ) : ℝ) * (1 / (m k : ℝ) - qStarM (Mseq k))|
          ≤ |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + |((n k - 2 : ℕ) : ℝ) * (1 / (m k : ℝ) - qStarM (Mseq k))| :=
            abs_sub _ _
        _ = |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + ((n k - 2 : ℕ) : ℝ) * (1 / (m k : ℝ) - qStarM (Mseq k)) := by
            rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hq_le))]
        _ ≤ |((n k - 2 : ℕ) : ℝ) / (m k : ℝ) - lam| + ((n k - 2 : ℕ) : ℝ) * (α / (m k : ℝ) ^ 2) := by gcongr
        _ = _ := by ring
    have ht2 : ((n k - 2 : ℕ) : ℝ) * qStarM (Mseq k) ^ 2 ≤ ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2 := by
      have hq2 : qStarM (Mseq k) ^ 2 ≤ (1 / (m k : ℝ)) ^ 2 := pow_le_pow_left₀ hq_ioo.1.le hq_le 2
      calc ((n k - 2 : ℕ) : ℝ) * qStarM (Mseq k) ^ 2 ≤ ((n k - 2 : ℕ) : ℝ) * (1 / (m k : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hq2 (Nat.cast_nonneg _)
        _ = ((n k - 2 : ℕ) : ℝ) / (m k : ℝ) ^ 2 := by ring
    linarith
  have hU_lim : Tendsto U atTop (𝓝 (mcafeeConst SM.toMarket * lam ^ 2 * Real.exp (-lam))) := by
    have hinv : Tendsto (fun k => (1 : ℝ) / (m k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_top
    have hcoef : Tendsto (fun k => ((n k : ℝ) * ((n k : ℝ) - 1)) / (m k : ℝ) ^ 2) atTop (𝓝 (lam ^ 2)) := by
      have h := hratio.mul (hratio.sub hinv)
      have hval : lam * (lam - 0) = lam ^ 2 := by ring
      rw [hval] at h
      refine h.congr fun k => ?_
      have hm_ne : (m k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hm2 k; omega)
      field_simp [hm_ne]
    exact ((hcoef.const_mul (mcafeeConst SM.toMarket)).mul hA_lim)
  -- Sandwich: `L_k ≤ m_k³ * epsHier ≤ m_k³ * epsBIC ≤ U_k` eventually
  let Hseq : ℕ → ℝ := fun k => (m k : ℝ) ^ 3 * epsHier (Mseq k) 0 le_rfl zero_lt_one
  let Bseq : ℕ → ℝ := fun k => (m k : ℝ) ^ 3 * epsBIC (Mseq k) (Pseq k) 0
  let Lseq : ℕ → ℝ := fun k =>
    (m k : ℝ) ^ 3 * (reserveIncreaseRev (Mseq k) P.P 0 (1 / (m k : ℝ) - 2 / (m k : ℝ) ^ 2) -
      baselineRev (Mseq k) P.P)
  have hH_le_B : ∀ k, Hseq k ≤ Bseq k := fun k =>
    mul_le_mul_of_nonneg_left (epsHier_le_epsBIC (Mseq k) (Pseq k) le_rfl zero_lt_one).2
      (pow_nonneg (Nat.cast_nonneg _) 3)
  have hH_nn : ∀ k, 0 ≤ Hseq k := fun k =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3)
      (epsHier_le_epsBIC (Mseq k) (Pseq k) le_rfl zero_lt_one).1
  have hB_le_U : ∀ᶠ k in atTop, Bseq k ≤ U k := by
    filter_upwards [hm_top.eventually (Filter.eventually_ge_atTop ((2 * mCurv SM : ℕ) : ℝ))] with k hmk
    have hmc : 2 * mCurv SM ≤ m k := by exact_mod_cast hmk
    have hm_ne : (m k : ℝ) ≠ 0 := (Mseq k).m_pos_real.ne'
    have hmaster := (mcafee_bic_master_rate SM P ha (hm2 k) (hn2 k) hmc).2
    have hmul : Bseq k ≤ (m k : ℝ) ^ 3 * (mcafeeConst SM.toMarket *
        (((n k : ℝ) * ((n k : ℝ) - 1)) / (m k : ℝ) ^ 5) *
        (Mseq k).A (vStar (Mseq k)) ^ (n k - 2)) :=
      mul_le_mul_of_nonneg_left hmaster (pow_nonneg (Nat.cast_nonneg _) 3)
    have hrew : (m k : ℝ) ^ 3 * (mcafeeConst SM.toMarket * (((n k : ℝ) * ((n k : ℝ) - 1)) / (m k : ℝ) ^ 5) *
        (Mseq k).A (vStar (Mseq k)) ^ (n k - 2)) = U k := by
      dsimp [U]; field_simp [hm_ne]
    rwa [hrew] at hmul
  obtain ⟨hL_le_H, hL_lim⟩ := mcafee_lower_bound_limit SM P ha hm2 hn2 hlam hm_top hratio
  have hU_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop U := hU_lim.isBoundedUnder_le
  have hB_bdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop Bseq :=
    hU_bdd.mono_le hB_le_U
  have hB_bdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop Bseq :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall fun k => (hH_nn k).trans (hH_le_B k))⟩
  have hH_bdd_le : Filter.IsBoundedUnder (· ≤ ·) atTop Hseq :=
    hB_bdd_le.mono_le (Eventually.of_forall hH_le_B)
  have hH_bdd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop Hseq :=
    ⟨0, Filter.eventually_map.mpr (Eventually.of_forall hH_nn)⟩
  have h1 : (2 * lam ^ 2 * Real.exp (-lam)) / (3 * SM.f 0) ≤ Filter.liminf Hseq atTop := by
    rw [← hL_lim.liminf_eq]
    exact Filter.liminf_le_liminf hL_le_H hL_lim.isBoundedUnder_ge hH_bdd_le.isCoboundedUnder_ge
  have h2 : Filter.liminf Hseq atTop ≤ Filter.limsup Bseq atTop :=
    (Filter.liminf_le_limsup hH_bdd_le hH_bdd_ge).trans
      (Filter.limsup_le_limsup (Eventually.of_forall hH_le_B) hH_bdd_ge.isCoboundedUnder_le hB_bdd_le)
  have h3 : Filter.limsup Bseq atTop ≤ mcafeeConst SM.toMarket * lam ^ 2 * Real.exp (-lam) := by
    rw [← hU_lim.limsup_eq]
    exact Filter.limsup_le_limsup hB_le_U hB_bdd_ge.isCoboundedUnder_le hU_bdd
  obtain ⟨hbase_pos, hbase_lim⟩ := mcafee_baseline_rev_limit SM P ha hm2 hn2 hlam hm_top hratio
  exact ⟨h1, h2, h3, hbase_pos, hbase_lim⟩

/-- **Theorem `thm_mcafee_limit` (McAfee / Peters--Severinov Competitive Limit)**:
Unified packaging of Part (i) (covered markets `a > 0`: exact BIC equilibrium and `m * ρ* → λ * a`)
and Part (ii) (uncovered markets `a = 0`: master BIC rate `O(n(n-1) m⁻⁵ A(v_m*)^(n-2))`,
exact cubic `Θ(m⁻³)` BIC rate, and positive baseline revenue limit). -/
theorem thm_mcafee_limit (SM : SmoothMarket) (P : SM.toMarket.InverseDemand) :
    (0 < SM.a →
      (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n),
        mCurv SM ≤ m → mCov SM ≤ m →
        let M' := (SM.withMN m n hm hn).toMarket
        let P' := P.withMN m n hm hn
        (∀ (mech : HierarchicalMech) (θ : VisitStrategy M'),
          IsSR M' (unilateralProfile M' mech M'.rhoStar M'.rhoStar_nonneg (int_rhoStar_lt_one M').le) θ →
          sellerRev M' mech θ 0 ≤
            sellerRev M' (SPA M'.rhoStar M'.rhoStar_nonneg (int_rhoStar_lt_one M').le) (uniformVisit M') 0) ∧
        (∀ {q0 t0 ell : ℝ} {t : ℝ → ℝ},
          0 ≤ t0 → t0 ≤ 1 → t0 + ((m : ℝ) - 1) * q0 = 1 → 0 ≤ ell →
          MonotoneOn t (Icc 0 q0) → (∀ q ∈ Icc (0 : ℝ) q0, 0 ≤ t q ∧ t q ≤ t0) →
          BorderFeasible M' q0 t →
          (n : ℝ) * SM.a * (excessSupply M' t q0 + cm_convexityGap n q0 t0) ≤ ell →
          pathRev M' P'.P M'.rhoStar q0 t0 ell t ≤ baselineRev M' P'.P)) ∧
      (∀ {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k) {lam : ℝ} (_hlam : 0 < lam),
        Tendsto (fun k => (m k : ℝ)) atTop atTop →
        Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam) →
        Tendsto (fun k => (m k : ℝ) * (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
          atTop (𝓝 (lam * SM.a)) ∧
        Tendsto (fun k => (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
          atTop (𝓝 0))) ∧
    (SM.a = 0 →
      (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n), 2 * mCurv SM ≤ m →
        epsBIC (SM.withMN m n hm hn).toMarket (P.withMN m n hm hn) 0 ≤
          mcafeeConst SM.toMarket * (((n : ℝ) * ((n : ℝ) - 1)) / (m : ℝ) ^ 5) *
            (SM.withMN m n hm hn).toMarket.A (vStar (SM.withMN m n hm hn).toMarket) ^ (n - 2)) ∧
      (∀ {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k) {lam : ℝ} (_hlam : 0 < lam),
        Tendsto (fun k => (m k : ℝ)) atTop atTop →
        Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam) →
        let Mseq := fun k => (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket
        let Pseq := fun k => P.withMN (m k) (n k) (hm2 k) (hn2 k)
        (2 * lam ^ 2 * Real.exp (-lam)) / (3 * SM.f 0) ≤
          Filter.liminf (fun k => (m k : ℝ) ^ 3 * epsHier (Mseq k) 0 le_rfl zero_lt_one) atTop ∧
        Filter.liminf (fun k => (m k : ℝ) ^ 3 * epsHier (Mseq k) 0 le_rfl zero_lt_one) atTop ≤
          Filter.limsup (fun k => (m k : ℝ) ^ 3 * epsBIC (Mseq k) (Pseq k) 0) atTop ∧
        Filter.limsup (fun k => (m k : ℝ) ^ 3 * epsBIC (Mseq k) (Pseq k) 0) atTop ≤
          mcafeeConst SM.toMarket * lam ^ 2 * Real.exp (-lam) ∧
        0 < lam ^ 2 * ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z) ∧
        Tendsto (fun k => sellerRev (Mseq k) (SPA 0 le_rfl zero_le_one) (uniformVisit _) 0)
          atTop (𝓝 (lam ^ 2 * ∫ z in (0 : ℝ)..1, z * P.P z * Real.exp (-lam * z))))) :=
  ⟨fun ha => thm_mcafee_limit_covered SM P ha,
   fun ha => ⟨fun _ _ hm hn hmc => (mcafee_bic_master_rate SM P ha hm hn hmc).2,
              fun {_ _} hm2 hn2 {_} hlam hm_top hratio =>
                thm_mcafee_limit_uncovered SM P ha hm2 hn2 hlam hm_top hratio⟩⟩

end McAfeeLimit

end AuctionCompetition
