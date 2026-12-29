import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Remark1BIC
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equilibrium When Reserves Bind: Random Reserves

Formalization of `notes/random-reserve-equilibrium.tex`:
- **Equilibrium Reserve CDF `HStar`**: For any `M : Market` with `m ≥ 2`, `n ≥ 2`, `a ∈ [0, 1)`,
  define `v* = inf {v ∈ [a, 1] | ψ_m(v) ≥ 0}` and `H*` with `H* = 1` on `[v*, 1]`, `H*(0) = 0`,
  and `d/dv ln H*(v) = ((n - 1) / (m - 1)) * (Q(v) - v f(v)) / (v A(v))` on `(0, v*)`.
- **Theorem 1 (`thm_random_reserve_eq`)**: If `ψ_m` is nondecreasing on `[a, 1]`, then for every
  `a ∈ [0, 1)`, `m ≥ 2`, `n ≥ 2`, the symmetric profile `SPA(H*)^m` is an equilibrium against all
  arbitrary `AnonymousBICMech` deviations under every sequentially rational continuation.
- **Corollary 1 (`cor_random_reserve_special_cases`)**:
  (i) Covered market `ψ_m(a) ≥ 0`: `H*(v) = (v / a)^((n-1)/(m-1)^2)` on `[0, a]`, mean `ρ*`,
      and payoff equivalence with `SPA(ρ*)`.
  (ii) Uniform `[0, 1]`: closed form on `[0, 1/(m+1)]`, and `H*(v) = (256/27) v / (1 + v)^4`
      at `m = n = 2`.
  (iii) Factorization `H* = H_1^(n-1)`, fixed-`m` large-`n` limit (`H*_n(v* - ε) → 0`),
      and `m, n → ∞` limit at `a = 0` (`H*_{m,n}(ε) = 1` eventually).
-/

open MeasureTheory Set Filter Topology
open scoped Classical

namespace AuctionCompetition

/-! ### Part 1: Threshold `rrVStar` and Equilibrium Reserve CDF `HStar` -/

section HStarDef

variable (M : Market)

/-- Symmetric tail mass `Q(v) = (1 - F(v)) / m`. -/
noncomputable def Q (v : ℝ) : ℝ :=
  (1 - M.F v) / (M.m : ℝ)

/-- Cournot's threshold `v* = min {v ∈ [a, 1] | ψ_m ≥ 0 on [v, 1]}`. -/
noncomputable def rrVStar : ℝ :=
  sInf {v ∈ Icc M.a 1 | ∀ w ∈ Icc v 1, 0 ≤ M.psi w}

/-- Log-derivative rate `((n - 1)/(m - 1)) * (Q(v) - v f(v)) / (v A(v))` of `H*`. -/
noncomputable def HStarRate (v : ℝ) : ℝ :=
  ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) * ((Q M v - v * M.f v) / (v * M.A v))

/-- The positive part of `HStarRate`. The paper defines `H*` only if `ψ_m ≤ 0` on `[a, v*)`, and then
`HRate = HStarRate` on `(0, v*)` (`HRate_eq`). Taking the positive part makes `H*` a distribution
function in every market, which saves us from carrying this condition around. -/
noncomputable def HRate (v : ℝ) : ℝ := max (HStarRate M v) 0

/-- Equilibrium random-reserve CDF `H*`. -/
noncomputable def HStar (v : ℝ) : ℝ :=
  if v ≤ 0 then 0
  else if rrVStar M ≤ v then 1
  else Real.exp (-(∫ u in v..(rrVStar M), HRate M u))

/-- Density `h*(v) = H*(v) * HRate(v)` on `(0, v*)`, and `0` elsewhere. -/
noncomputable def hStar (v : ℝ) : ℝ :=
  if 0 < v ∧ v < rrVStar M then HStar M v * HRate M v else 0

lemma Q_eq_one_sub_A (v : ℝ) : Q M v = 1 - M.A v := by
  unfold Q Market.A; ring

lemma A_eq_one_sub_Q (v : ℝ) : M.A v = 1 - Q M v := by
  unfold Q Market.A; ring

lemma Q_nonneg {v : ℝ} (hv : v ≤ 1) : 0 ≤ Q M v := by
  unfold Q
  exact div_nonneg (sub_nonneg.mpr (M.F_mem_Icc_Iic hv).2) M.m_pos_real.le

lemma Q_le_inv_m {v : ℝ} (hv : v ≤ 1) : Q M v ≤ 1 / (M.m : ℝ) := by
  unfold Q
  exact div_le_div_of_nonneg_right (by linarith [(M.F_mem_Icc_Iic hv).1]) M.m_pos_real.le

lemma Q_le_one {v : ℝ} (hv : v ≤ 1) : Q M v ≤ 1 := by
  have hm : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have h := Q_le_inv_m M hv
  have h1 : 1 / (M.m : ℝ) ≤ 1 := by rw [div_le_one M.m_pos_real]; linarith
  exact h.trans h1

lemma Q_one : Q M 1 = 0 := by
  simp [Q, M.hF_1]

lemma Q_below_a {v : ℝ} (hv : v ≤ M.a) : Q M v = 1 / (M.m : ℝ) := by
  simp [Q, M.hF_below v hv]

lemma A_below_a {v : ℝ} (hv : v ≤ M.a) : M.A v = ((M.m : ℝ) - 1) / (M.m : ℝ) := by
  rw [A_eq_one_sub_Q, Q_below_a M hv]
  have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
  field_simp

lemma Q_continuousOn_Iic : ContinuousOn (Q M) (Iic 1) :=
  (continuousOn_const.sub M.F_continuousOn_Iic).div_const _

lemma Q_sub {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    Q M v - Q M u = ∫ t in u..v, (-M.f t / (M.m : ℝ)) := by
  have hF := M.integral_f hu hv
  have hcongr : ∫ t in u..v, (-M.f t / (M.m : ℝ)) = -(∫ t in u..v, M.f t) / (M.m : ℝ) := by
    simp_rw [neg_div, div_eq_mul_inv]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
  rw [hcongr, hF]
  unfold Q; ring

lemma Q_sub_vf_eq_neg_f_psi {v : ℝ} (hv : v ∈ Icc M.a 1) :
    Q M v - v * M.f v = -M.f v * M.psi v := by
  unfold Q Market.psi
  have hf : M.f v ≠ 0 := (M.hf_pos v hv).ne'
  have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
  field_simp
  ring

lemma psi_continuousOn : ContinuousOn M.psi (Icc M.a 1) := by
  unfold Market.psi
  refine continuousOn_id.sub ((continuousOn_const.sub M.F_continuousOn).div
    (continuousOn_const.mul M.hf_cont) (fun v hv => mul_ne_zero M.m_pos_real.ne' (M.hf_pos v hv).ne'))

lemma psi_one : M.psi 1 = 1 := by
  simp [Market.psi, M.hF_1]

lemma psi_zero_neg (ha : M.a = 0) : M.psi 0 < 0 := by
  unfold Market.psi
  have h0 : (0 : ℝ) ∈ Icc M.a 1 := ⟨ha.le, zero_le_one⟩
  have hF0 : M.F 0 = 0 := ha ▸ M.hF_a
  rw [hF0, sub_zero, zero_sub, neg_lt_zero]
  exact div_pos one_pos (mul_pos M.m_pos_real (M.hf_pos 0 h0))

lemma rrVStar_set_nonempty : ({v ∈ Icc M.a 1 | ∀ w ∈ Icc v 1, 0 ≤ M.psi w}).Nonempty :=
  ⟨1, right_mem_Icc.mpr M.ha1.le, fun w hw => by
    rw [le_antisymm hw.2 hw.1, psi_one]; exact zero_le_one⟩

lemma rrVStar_set_bddBelow : BddBelow {v ∈ Icc M.a 1 | ∀ w ∈ Icc v 1, 0 ≤ M.psi w} :=
  ⟨M.a, fun _ hv => hv.1.1⟩

lemma rrVStar_mem_Icc : rrVStar M ∈ Icc M.a 1 := by
  obtain ⟨v, hv⟩ := rrVStar_set_nonempty M
  exact ⟨le_csInf ⟨v, hv⟩ (fun _ hv => hv.1.1), (csInf_le (rrVStar_set_bddBelow M) hv).trans hv.1.2⟩

lemma rrVStar_lt_one : rrVStar M < 1 := by
  have hcont : ContinuousWithinAt M.psi (Icc M.a 1) 1 :=
    psi_continuousOn M 1 (right_mem_Icc.mpr M.ha1.le)
  have h1 : 0 < M.psi 1 := by rw [psi_one]; exact zero_lt_one
  have hev : ∀ᶠ v in 𝓝[Icc M.a 1] (1 : ℝ), 0 < M.psi v :=
    hcont.eventually (Ioi_mem_nhds h1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let w := max M.a (1 - ε / 2)
  have hw_lt1 : w < 1 := max_lt M.ha1 (by linarith)
  have hw_mem : w ∈ Icc M.a 1 := ⟨le_max_left _ _, hw_lt1.le⟩
  have hv_le : rrVStar M ≤ w := csInf_le (rrVStar_set_bddBelow M) ⟨hw_mem, fun t ht => by
    refine (hball ?_ ⟨hw_mem.1.trans ht.1, ht.2⟩).le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
    have : 1 - ε / 2 ≤ w := le_max_right _ _
    linarith [ht.1]⟩
  exact lt_of_le_of_lt hv_le hw_lt1

/-- `ψ_m ≥ 0` on `[v*, 1]`. -/
lemma psi_nonneg_above {w : ℝ} (hw : w ∈ Icc (rrVStar M) 1) : 0 ≤ M.psi w := by
  have key : ∀ w, rrVStar M < w → w ≤ 1 → 0 ≤ M.psi w := fun w h1 h2 => by
    obtain ⟨v, hv, hvw⟩ := exists_lt_of_csInf_lt (rrVStar_set_nonempty M) h1
    exact hv.2 w ⟨hvw.le, h2⟩
  rcases hw.1.eq_or_lt with h | h
  · have hlt := rrVStar_lt_one M
    have ht : Tendsto M.psi (𝓝[Ioc (rrVStar M) 1] (rrVStar M)) (𝓝 (M.psi (rrVStar M))) :=
      (psi_continuousOn M _ (rrVStar_mem_Icc M)).mono_left
        (nhdsWithin_mono _ fun u hu => ⟨(rrVStar_mem_Icc M).1.trans hu.1.le, hu.2⟩)
    have hne : (𝓝[Ioc (rrVStar M) 1] (rrVStar M)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ioc hlt.ne]; exact left_mem_Icc.mpr hlt.le)
    rw [← h]
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun u hu => key u hu.1 hu.2)
  · exact key w h hw.2

lemma psi_rrVStar_nonneg : 0 ≤ M.psi (rrVStar M) :=
  psi_nonneg_above M ⟨le_rfl, (rrVStar_mem_Icc M).2⟩

lemma rrVStar_le {v : ℝ} (hv : v ∈ Icc M.a 1) (h : ∀ w ∈ Icc v 1, 0 ≤ M.psi w) :
    rrVStar M ≤ v := csInf_le (rrVStar_set_bddBelow M) ⟨hv, h⟩

/-- Below `v*`, marginal revenue is negative at some higher value below `v*`. -/
lemma exists_psi_neg {v : ℝ} (hv : v ∈ Ico M.a (rrVStar M)) :
    ∃ w ∈ Ico v (rrVStar M), M.psi w < 0 := by
  by_contra hcon
  push Not at hcon
  have hle : rrVStar M ≤ v := rrVStar_le M ⟨hv.1, hv.2.le.trans (rrVStar_mem_Icc M).2⟩
    fun w hw => by
      rcases lt_or_ge w (rrVStar M) with h | h
      · exact hcon w ⟨hw.1, h⟩
      · exact psi_nonneg_above M ⟨h, hw.2⟩
  linarith [hv.2]

lemma psi_neg_of_lt_rrVStar (hpsi : MonotoneOn M.psi (Icc M.a 1)) {v : ℝ}
    (hv : v ∈ Ico M.a (rrVStar M)) : M.psi v < 0 := by
  obtain ⟨w, hw, hneg⟩ := exists_psi_neg M hv
  have hv1 := (rrVStar_mem_Icc M).2
  exact (hpsi ⟨hv.1, hv.2.le.trans hv1⟩ ⟨hv.1.trans hw.1, hw.2.le.trans hv1⟩ hw.1).trans_lt hneg

lemma rrVStar_pos : 0 < rrVStar M := by
  rcases eq_or_lt_of_le M.ha0 with ha0 | hapos
  · by_contra hle
    push Not at hle
    have hv0 : rrVStar M = 0 := le_antisymm hle (ha0.le.trans (rrVStar_mem_Icc M).1)
    have h1 := psi_rrVStar_nonneg M
    rw [hv0] at h1
    linarith [psi_zero_neg M ha0.symm]
  · exact lt_of_lt_of_le hapos (rrVStar_mem_Icc M).1

lemma rrVStar_eq_a_of_psi_nonneg (h : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) : rrVStar M = M.a :=
  le_antisymm (rrVStar_le M (left_mem_Icc.mpr M.ha1.le) h) (rrVStar_mem_Icc M).1

lemma psi_nonneg_of_monotone (hpsi : MonotoneOn M.psi (Icc M.a 1)) (h : 0 ≤ M.psi M.a) :
    ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v := fun _ hv =>
  h.trans (hpsi (left_mem_Icc.mpr M.ha1.le) hv hv.1)

lemma psi_rrVStar_eq_zero_of_a_lt_rrVStar (h : M.a < rrVStar M) : M.psi (rrVStar M) = 0 := by
  refine le_antisymm ?_ (psi_rrVStar_nonneg M)
  by_contra hpos
  push Not at hpos
  have hv := rrVStar_mem_Icc M
  have hev : ∀ᶠ v in 𝓝[Icc M.a 1] (rrVStar M), 0 < M.psi v :=
    (psi_continuousOn M _ hv).eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  obtain ⟨w, hw, hneg⟩ := exists_psi_neg M (v := max M.a (rrVStar M - ε / 2))
    ⟨le_max_left _ _, max_lt h (by linarith)⟩
  have h1 := (le_max_right _ _).trans hw.1
  have := hball (y := w) (by rw [Real.dist_eq, abs_of_nonpos (by linarith [hw.2])]; linarith)
    ⟨(le_max_left _ _).trans hw.1, hw.2.le.trans hv.2⟩
  linarith

lemma HStarRate_below_a {v : ℝ} (hv0 : 0 < v) (hva : v < M.a) :
    HStarRate M v = ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 / v := by
  unfold HStarRate
  rw [M.hf_below v hva, mul_zero, sub_zero, Q_below_a M hva.le, A_below_a M hva.le]
  have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
  have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
  have hv : v ≠ 0 := hv0.ne'
  field_simp

lemma HStarRate_above_a {v : ℝ} (hv : v ∈ Icc M.a 1) :
    HStarRate M v = -(((M.n : ℝ) - 1) / ((M.m : ℝ) - 1)) * (M.f v * M.psi v / (v * M.A v)) := by
  unfold HStarRate
  rw [Q_sub_vf_eq_neg_f_psi M hv]
  ring

lemma HRate_nonneg (v : ℝ) : 0 ≤ HRate M v := le_max_right _ _

/-- If `ψ_m ≤ 0` on `[a, v*)`, then `HRate` is the rate in the paper. -/
lemma HRate_eq (hneg : ∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) {v : ℝ} (hv0 : 0 < v)
    (hv : v < rrVStar M) : HRate M v = HStarRate M v := by
  refine max_eq_left ?_
  by_cases hva : v < M.a
  · rw [HStarRate_below_a M hv0 hva]
    exact div_nonneg (div_pos M.n_sub_one_pos_real (sq_pos_of_pos M.m_sub_one_pos_real)).le hv0.le
  · push Not at hva
    have hv_icc : v ∈ Icc M.a 1 := ⟨hva, hv.le.trans (rrVStar_mem_Icc M).2⟩
    rw [HStarRate_above_a M hv_icc]
    have hf : 0 < M.f v := M.hf_pos v hv_icc
    have hA : 0 < M.A v := M.A_pos hv_icc.2
    have hcoef : 0 < ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) :=
      div_pos M.n_sub_one_pos_real M.m_sub_one_pos_real
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hcoef.le)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hf.le (hneg v ⟨hva, hv⟩))
        (mul_pos hv0 hA).le)

lemma HRate_below_a {v : ℝ} (hv0 : 0 < v) (hva : v < M.a) :
    HRate M v = ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 / v := by
  unfold HRate
  rw [HStarRate_below_a M hv0 hva]
  exact max_eq_left
    (div_nonneg (div_pos M.n_sub_one_pos_real (sq_pos_of_pos M.m_sub_one_pos_real)).le hv0.le)

lemma HRate_pos_of_psi_neg {v : ℝ} (hv0 : 0 < v) (hv : v ∈ Icc M.a 1) (hneg : M.psi v < 0) :
    0 < HRate M v := by
  refine lt_max_of_lt_left ?_
  rw [HStarRate_above_a M hv]
  have hcoef : 0 < ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) :=
    div_pos M.n_sub_one_pos_real M.m_sub_one_pos_real
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos hcoef)
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (M.hf_pos v hv) hneg) (mul_pos hv0 (M.A_pos hv.2)))

lemma HStarRate_continuousOn_below_a {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (HStarRate M) (Ico ε M.a) := by
  have hc : ContinuousOn (fun v => ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 / v) (Ico ε M.a) :=
    continuousOn_const.div continuousOn_id (fun v hv => (lt_of_lt_of_le hε hv.1).ne')
  exact hc.congr (fun v hv => HStarRate_below_a M (lt_of_lt_of_le hε hv.1) hv.2)

lemma HStarRate_continuousOn_above_a {ε : ℝ} (hε : 0 < ε) (hεa : M.a ≤ ε) :
    ContinuousOn (HStarRate M) (Icc ε 1) := by
  unfold HStarRate
  refine continuousOn_const.mul ?_
  have hnum : ContinuousOn (fun v => Q M v - v * M.f v) (Icc ε 1) :=
    ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self).sub
      (continuousOn_id.mul (M.hf_cont.mono (Icc_subset_Icc_left hεa)))
  have hden : ContinuousOn (fun v => v * M.A v) (Icc ε 1) :=
    continuousOn_id.mul ((M.A_continuousOn_Iic).mono Icc_subset_Iic_self)
  exact hnum.div hden (fun v hv => mul_ne_zero (lt_of_lt_of_le hε hv.1).ne' (M.A_pos hv.2).ne')

lemma HStarRate_intervalIntegrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) : IntervalIntegrable (HStarRate M) volume u v := by
  suffices h : ∀ x y : ℝ, 0 < x → x ≤ y → y ≤ 1 → IntervalIntegrable (HStarRate M) volume x y by
    rcases le_total u v with hle | hle
    · exact h u v hu hle hv1
    · exact (h v u hv hle hu1).symm
  intro x y hx hxy hy1
  by_cases hya : y ≤ M.a
  · have hc : ContinuousOn (fun t => ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 / t) (Icc x y) :=
      continuousOn_const.div continuousOn_id (fun t ht => (lt_of_lt_of_le hx ht.1).ne')
    refine (hc.intervalIntegrable_of_Icc hxy).congr_ae ?_
    change ∀ᵐ t ∂(volume.restrict (uIoc x y)), _ = HStarRate M t
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ y := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le hxy] at hmem
    exact (HStarRate_below_a M (lt_trans hx hmem.1) (lt_of_lt_of_le (lt_of_le_of_ne hmem.2 ht) hya)).symm
  · push Not at hya
    by_cases hxa : M.a ≤ x
    · exact ((HStarRate_continuousOn_above_a M hx hxa).mono
        (Icc_subset_Icc_right hy1)).intervalIntegrable_of_Icc hxy
    · push Not at hxa
      have h1 : IntervalIntegrable (HStarRate M) volume x M.a := by
        have hc : ContinuousOn (fun t => ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 / t) (Icc x M.a) :=
          continuousOn_const.div continuousOn_id (fun t ht => (lt_of_lt_of_le hx ht.1).ne')
        refine (hc.intervalIntegrable_of_Icc hxa.le).congr_ae ?_
        change ∀ᵐ t ∂(volume.restrict (uIoc x M.a)), _ = HStarRate M t
        rw [ae_restrict_iff' measurableSet_uIoc]
        have hne : ∀ᵐ t ∂volume, t ≠ M.a := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with t ht hmem
        rw [uIoc_of_le hxa.le] at hmem
        exact (HStarRate_below_a M (lt_trans hx hmem.1) (lt_of_le_of_ne hmem.2 ht)).symm
      have h2 : IntervalIntegrable (HStarRate M) volume M.a y :=
        ((HStarRate_continuousOn_above_a M (lt_trans hx hxa) le_rfl).mono
          (Icc_subset_Icc_right hy1)).intervalIntegrable_of_Icc hya.le
      exact h1.trans h2

lemma HRate_continuousOn_below_a {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (HRate M) (Ico ε M.a) :=
  (HStarRate_continuousOn_below_a M hε).sup continuousOn_const

lemma HRate_continuousOn_above_a {ε : ℝ} (hε : 0 < ε) (hεa : M.a ≤ ε) :
    ContinuousOn (HRate M) (Icc ε 1) :=
  (HStarRate_continuousOn_above_a M hε hεa).sup continuousOn_const

lemma HRate_intervalIntegrable {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hu1 : u ≤ 1) (hv1 : v ≤ 1) : IntervalIntegrable (HRate M) volume u v := by
  have h := HStarRate_intervalIntegrable M hu hv hu1 hv1
  exact ⟨h.1.pos_part, h.2.pos_part⟩

lemma HStar_zero : HStar M 0 = 0 := by
  simp [HStar]

lemma HStar_of_le_zero {v : ℝ} (hv : v ≤ 0) : HStar M v = 0 := by
  simp [HStar, hv]

lemma HStar_of_rrVStar_le {v : ℝ} (hv : rrVStar M ≤ v) : HStar M v = 1 := by
  have hv0 : ¬ v ≤ 0 := not_le.mpr (lt_of_lt_of_le (rrVStar_pos M) hv)
  simp [HStar, hv0, hv]

lemma HStar_rrVStar : HStar M (rrVStar M) = 1 :=
  HStar_of_rrVStar_le M le_rfl

lemma HStar_one : HStar M 1 = 1 :=
  HStar_of_rrVStar_le M (rrVStar_mem_Icc M).2

lemma HStar_eq_exp {v : ℝ} (hv0 : 0 < v) (hv : v ≤ rrVStar M) :
    HStar M v = Real.exp (-(∫ u in v..(rrVStar M), HRate M u)) := by
  rcases eq_or_lt_of_le hv with rfl | hlt
  · rw [HStar_rrVStar, intervalIntegral.integral_same, neg_zero, Real.exp_zero]
  · simp [HStar, not_le.mpr hv0, not_le.mpr hlt]

lemma HStar_pos {v : ℝ} (hv0 : 0 < v) : 0 < HStar M v := by
  by_cases hv : rrVStar M ≤ v
  · rw [HStar_of_rrVStar_le M hv]; exact zero_lt_one
  · rw [HStar_eq_exp M hv0 (le_of_not_ge hv)]; exact Real.exp_pos _

lemma HStar_nonneg (v : ℝ) : 0 ≤ HStar M v := by
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [HStar_of_le_zero M hv0]
  · exact (HStar_pos M hv0).le

lemma HRate_integral_nonneg {u v : ℝ} (huv : u ≤ v) : 0 ≤ ∫ t in u..v, HRate M t :=
  intervalIntegral.integral_nonneg huv fun t _ => HRate_nonneg M t

/-- The integral of the rate up to `v*` is positive. -/
lemma HRate_integral_pos {u : ℝ} (hu : 0 < u) (huv : u < rrVStar M) :
    0 < ∫ t in u..(rrVStar M), HRate M t := by
  have hv := rrVStar_mem_Icc M
  -- a subinterval on which the rate is continuous and positive somewhere
  have hsub : ∀ x y : ℝ, u ≤ x → x < y → y ≤ rrVStar M → (y < M.a ∨ M.a ≤ x) →
      (∃ t ∈ Icc x y, 0 < HRate M t) → 0 < ∫ t in u..(rrVStar M), HRate M t := by
    intro x y hux hxy hyv hdisj hex
    have hx0 : 0 < x := hu.trans_le hux
    have hy1 := hyv.trans hv.2
    have hcont : ContinuousOn (HRate M) (Icc x y) := by
      rcases hdisj with h | h
      · exact (HRate_continuousOn_below_a M hx0).mono fun t ht => ⟨ht.1, ht.2.trans_lt h⟩
      · exact (HRate_continuousOn_above_a M hx0 h).mono (Icc_subset_Icc le_rfl hy1)
    have h1 := intervalIntegral.integral_pos hxy hcont (fun t _ => HRate_nonneg M t) hex
    have h2 := HRate_integral_nonneg M hux
    have h3 := HRate_integral_nonneg M hyv
    have hii := fun {p q : ℝ} (hp : u ≤ p) (hq : u ≤ q) (hp1 : p ≤ 1) (hq1 : q ≤ 1) =>
      HRate_intervalIntegrable M (hu.trans_le hp) (hu.trans_le hq) hp1 hq1
    have e1 := intervalIntegral.integral_add_adjacent_intervals
      (hii le_rfl hux (huv.le.trans hv.2) (hxy.le.trans hy1)) (hii hux (hux.trans hxy.le) (hxy.le.trans hy1) hy1)
    have e2 := intervalIntegral.integral_add_adjacent_intervals
      (hii le_rfl (hux.trans hxy.le) (huv.le.trans hv.2) hy1)
      (hii (hux.trans hxy.le) huv.le hy1 hv.2)
    linarith
  rcases lt_or_ge u M.a with h | h
  · refine hsub u ((u + M.a) / 2) le_rfl (by linarith) (by linarith [hv.1]) (Or.inl (by linarith))
      ⟨u, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [HRate_below_a M hu h]
    exact div_pos (div_pos M.n_sub_one_pos_real (sq_pos_of_pos M.m_sub_one_pos_real)) hu
  · obtain ⟨w, hw, hneg⟩ := exists_psi_neg M ⟨h, huv⟩
    exact hsub w (rrVStar M) hw.1 hw.2 le_rfl (Or.inr (h.trans hw.1)) ⟨w, ⟨le_rfl, hw.2.le⟩,
      HRate_pos_of_psi_neg M (hu.trans_le hw.1) ⟨h.trans hw.1, hw.2.le.trans hv.2⟩ hneg⟩

lemma HStar_le_one (v : ℝ) : HStar M v ≤ 1 := by
  by_cases hv0 : v ≤ 0
  · rw [HStar_of_le_zero M hv0]; exact zero_le_one
  · push Not at hv0
    by_cases hv : rrVStar M ≤ v
    · rw [HStar_of_rrVStar_le M hv]
    · push Not at hv
      rw [HStar_eq_exp M hv0 hv.le, Real.exp_le_one_iff]
      linarith [HRate_integral_pos M hv0 hv]

lemma HStar_lt_one {v : ℝ} (hv : v < rrVStar M) : HStar M v < 1 := by
  by_cases hv0 : v ≤ 0
  · rw [HStar_of_le_zero M hv0]; exact zero_lt_one
  · push Not at hv0
    rw [HStar_eq_exp M hv0 hv.le, Real.exp_lt_one_iff]
    linarith [HRate_integral_pos M hv0 hv]

lemma HStar_monotoneOn : MonotoneOn (HStar M) (Icc 0 (rrVStar M)) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [HStar_zero]; exact HStar_nonneg M v
  · rw [HStar_eq_exp M hu0 hu.2, HStar_eq_exp M (hu0.trans_le huv) hv.2, Real.exp_le_exp]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (HRate_intervalIntegrable M hu0 (hu0.trans_le huv)
        (hu.2.trans (rrVStar_mem_Icc M).2) (hv.2.trans (rrVStar_mem_Icc M).2))
      (HRate_intervalIntegrable M (hu0.trans_le huv) (rrVStar_pos M)
        (hv.2.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
    have hpos := HRate_integral_nonneg M huv
    linarith

lemma HStar_mono : Monotone (HStar M) := by
  intro u v huv
  by_cases hv0 : v ≤ 0
  · rw [HStar_of_le_zero M (huv.trans hv0), HStar_of_le_zero M hv0]
  · push Not at hv0
    by_cases hu0 : u ≤ 0
    · rw [HStar_of_le_zero M hu0]; exact HStar_nonneg M v
    · push Not at hu0
      by_cases hv : rrVStar M ≤ v
      · rw [HStar_of_rrVStar_le M hv]; exact HStar_le_one M u
      · push Not at hv
        exact HStar_monotoneOn M ⟨hu0.le, huv.trans hv.le⟩ ⟨hv0.le, hv.le⟩ huv

lemma HStar_tendsto_zero_right : Tendsto (HStar M) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  -- Show `∫ u in v..(rrVStar M), HRate M u → +∞` as `v → 0⁺`
  suffices hinf : Tendsto (fun v => ∫ u in v..(rrVStar M), HRate M u) (𝓝[>] (0 : ℝ)) atTop by
    have hexp : Tendsto (fun v => Real.exp (-(∫ u in v..(rrVStar M), HRate M u))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hinf)
    refine hexp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (rrVStar_pos M)] with v hv
    exact (HStar_eq_exp M hv.1 hv.2.le).symm
  -- Find `δ ∈ (0, rrVStar M]` and `c > 0` such that `HRate M u ≥ c / u` on `(0, δ)`
  have hbound : ∃ δ > 0, δ ≤ rrVStar M ∧ ∃ c > 0, ∀ u ∈ Ioo (0 : ℝ) δ, c / u ≤ HRate M u := by
    rcases lt_or_ge 0 M.a with hapos | ha0
    · refine ⟨M.a, hapos, (rrVStar_mem_Icc M).1,
        ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2,
        div_pos M.n_sub_one_pos_real (sq_pos_of_pos M.m_sub_one_pos_real), ?_⟩
      intro u hu
      rw [HRate_below_a M hu.1 hu.2]
    · have ha_eq : M.a = 0 := le_antisymm ha0 M.ha0
      let g : ℝ → ℝ := fun u => ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) * ((Q M u - u * M.f u) / M.A u)
      have hg0 : g 0 = ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 := by
        dsimp only [g]
        rw [zero_mul, sub_zero, Q_below_a M ha_eq.ge, A_below_a M ha_eq.ge]
        have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
        have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
        field_simp
      have hg_cont : ContinuousWithinAt g (Icc 0 1) 0 := by
        dsimp only [g]
        have h1 : ContinuousOn (fun u => Q M u - u * M.f u) (Icc 0 1) :=
          ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self).sub
            (continuousOn_id.mul (by rw [← ha_eq]; exact M.hf_cont))
        have h2 : ContinuousOn M.A (Icc 0 1) := (M.A_continuousOn_Iic).mono Icc_subset_Iic_self
        exact (continuousOn_const.mul (h1.div h2 (fun u hu => (M.A_pos hu.2).ne'))) 0
          (left_mem_Icc.mpr zero_le_one)
      have hc0 : 0 < ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 :=
        div_pos M.n_sub_one_pos_real (sq_pos_of_pos M.m_sub_one_pos_real)
      set c := ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2 / 2
      have hc : 0 < c := div_pos hc0 two_pos
      have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0, c < g u :=
        hg_cont.eventually (Ioi_mem_nhds (by rw [hg0]; dsimp only [c]; linarith))
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨ε, hε, hball⟩ := hev
      let δ := min (ε / 2) (rrVStar M)
      have hδ0 : 0 < δ := lt_min (half_pos hε) (rrVStar_pos M)
      refine ⟨δ, hδ0, min_le_right _ _, c, hc, fun u hu => ?_⟩
      have hu_icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans ((min_le_right _ _).trans (rrVStar_mem_Icc M).2)⟩
      have hdist : dist u 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact lt_of_lt_of_le hu.2 ((min_le_left _ _).trans (by linarith))
      have hgu : c < g u := hball hdist hu_icc
      have hrate_eq : HStarRate M u = g u / u := by
        unfold HStarRate; dsimp only [g]; ring
      refine le_trans ?_ (le_max_left (HStarRate M u) 0)
      rw [hrate_eq]
      exact div_le_div_of_nonneg_right hgu.le hu.1.le
  obtain ⟨δ, hδ0, hδ_le, c, hc, hge⟩ := hbound
  have hlog : Tendsto (fun v : ℝ => c * (Real.log δ - Real.log v)) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 : Tendsto (fun v : ℝ => -Real.log v) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    have h2 : Tendsto (fun v : ℝ => Real.log δ + (-Real.log v)) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.tendsto_atTop_add_const_left _ (Real.log δ) h1
    have h3 : Tendsto (fun v : ℝ => c * (Real.log δ + (-Real.log v))) (𝓝[>] (0 : ℝ)) atTop :=
      Filter.Tendsto.const_mul_atTop hc h2
    simpa only [sub_eq_add_neg] using h3
  refine Filter.tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [Ioo_mem_nhdsGT hδ0] with v hv
  have h1 : c * (Real.log δ - Real.log v) = ∫ u in v..δ, c / u := by
    have heq : (fun u : ℝ => c / u) = fun u => c * u⁻¹ := funext fun u => div_eq_mul_inv c u
    rw [heq, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hv.1 hδ0, Real.log_div hδ0.ne' hv.1.ne']
  have h2 : ∫ u in v..δ, c / u ≤ ∫ u in v..δ, HRate M u := by
    refine intervalIntegral.integral_mono_ae_restrict hv.2.le ?_ ?_ ?_
    · exact (continuousOn_const.div continuousOn_id
        (fun u (hu : u ∈ Icc v δ) => (lt_of_lt_of_le hv.1 hu.1).ne')).intervalIntegrable_of_Icc hv.2.le
    · exact HRate_intervalIntegrable M hv.1 hδ0
        (hv.2.le.trans (hδ_le.trans (rrVStar_mem_Icc M).2)) (hδ_le.trans (rrVStar_mem_Icc M).2)
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      have hne1 : ∀ᵐ u ∂volume, u ≠ v := by simp [ae_iff, measure_singleton]
      have hne2 : ∀ᵐ u ∂volume, u ≠ δ := by simp [ae_iff, measure_singleton]
      filter_upwards [hne1, hne2] with u hu1 hu2 hmem
      exact hge u ⟨lt_trans hv.1 (lt_of_le_of_ne hmem.1 (Ne.symm hu1)), lt_of_le_of_ne hmem.2 hu2⟩
  have h3 : 0 ≤ ∫ u in δ..(rrVStar M), HRate M u := by
    rcases eq_or_lt_of_le hδ_le with rfl | hlt
    · simp
    · exact (HRate_integral_pos M hδ0 hlt).le
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (HRate_intervalIntegrable M hv.1 hδ0
      (hv.2.le.trans (hδ_le.trans (rrVStar_mem_Icc M).2)) (hδ_le.trans (rrVStar_mem_Icc M).2))
    (HRate_intervalIntegrable M hδ0 (rrVStar_pos M)
      (hδ_le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
  linarith

lemma HStar_continuous : Continuous (HStar M) := by
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv0 | rfl | hv0
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem (Iio_mem_nhds hv0) (fun u hu => (HStar_of_le_zero M (le_of_lt hu)).symm))
  · rw [continuousAt_iff_continuous_left'_right']
    constructor
    · rw [ContinuousWithinAt, HStar_zero]
      exact tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall (fun u hu => (HStar_of_le_zero M (le_of_lt hu)).symm))
    · rw [ContinuousWithinAt, HStar_zero]
      exact HStar_tendsto_zero_right M
  · -- `0 < v`: check `v < rrVStar M`, `v = rrVStar M`, `rrVStar M < v`
    rcases lt_trichotomy v (rrVStar M) with hv_lt | rfl | hv_gt
    · -- On `(0, rrVStar M)`, `HStar u = exp (-∫ u..v*, HRate)` is continuous
      have hint : IntervalIntegrable (HRate M) volume (v / 2) (rrVStar M) :=
        HRate_intervalIntegrable M (half_pos hv0) (rrVStar_pos M)
          (by linarith [(rrVStar_mem_Icc M).2]) (rrVStar_mem_Icc M).2
      have hcont_int : ContinuousOn (fun u => ∫ t in (v / 2)..u, HRate M t) (Icc (v / 2) (rrVStar M)) := by
        have hion : IntegrableOn (HRate M) (uIcc (v / 2) (rrVStar M)) volume := by
          rw [uIcc_of_le (by linarith)]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hint
        simpa only [uIcc_of_le (show v / 2 ≤ rrVStar M by linarith)] using
          intervalIntegral.continuousOn_primitive_interval hion
      have hcont_at : ContinuousAt (fun u => ∫ t in (v / 2)..u, HRate M t) v :=
        hcont_int.continuousAt (Icc_mem_nhds (by linarith) hv_lt)
      have hexp_cont : ContinuousAt
          (fun u => Real.exp (-(∫ t in (v / 2)..(rrVStar M), HRate M t) +
            ∫ t in (v / 2)..u, HRate M t)) v :=
        Real.continuous_exp.continuousAt.comp (continuousAt_const.add hcont_at)
      refine hexp_cont.congr ?_
      filter_upwards [Ioo_mem_nhds (show v / 2 < v by linarith) hv_lt] with u hu
      have hu0 : 0 < u := lt_trans (half_pos hv0) hu.1
      rw [HStar_eq_exp M hu0 hu.2.le]
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (HRate_intervalIntegrable M (half_pos hv0) hu0
          (by linarith [(rrVStar_mem_Icc M).2]) (hu.2.le.trans (rrVStar_mem_Icc M).2))
        (HRate_intervalIntegrable M hu0 (rrVStar_pos M)
          (hu.2.le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
      linarith
    · rw [continuousAt_iff_continuous_left'_right']
      constructor
      · rw [ContinuousWithinAt, HStar_rrVStar]
        have hint : IntervalIntegrable (HRate M) volume (rrVStar M / 2) (rrVStar M) :=
          HRate_intervalIntegrable M (half_pos (rrVStar_pos M)) (rrVStar_pos M)
            (by linarith [(rrVStar_mem_Icc M).2]) (rrVStar_mem_Icc M).2
        have hcont_int : ContinuousWithinAt (fun u => ∫ t in (rrVStar M / 2)..u, HRate M t)
            (Icc (rrVStar M / 2) (rrVStar M)) (rrVStar M) := by
          have hle : rrVStar M / 2 ≤ rrVStar M := by linarith [rrVStar_pos M]
          have hion : IntegrableOn (HRate M) (uIcc (rrVStar M / 2) (rrVStar M)) volume := by
            rw [uIcc_of_le hle]
            exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hint
          have hc := intervalIntegral.continuousOn_primitive_interval hion
          rw [uIcc_of_le hle] at hc
          exact hc (rrVStar M) (right_mem_Icc.mpr hle)
        have htend_int : Tendsto (fun u => ∫ t in (rrVStar M / 2)..u, HRate M t)
            (𝓝[<] (rrVStar M)) (𝓝 (∫ t in (rrVStar M / 2)..(rrVStar M), HRate M t)) := by
          refine hcont_int.tendsto.mono_left ?_
          rw [nhdsWithin_le_iff]
          filter_upwards [Ioo_mem_nhdsLT (show rrVStar M / 2 < rrVStar M by linarith [rrVStar_pos M])] with u hu
          exact ⟨hu.1.le, hu.2.le⟩
        have hexp_t : Tendsto (fun u => Real.exp (-(∫ t in (rrVStar M / 2)..(rrVStar M), HRate M t) +
            ∫ t in (rrVStar M / 2)..u, HRate M t)) (𝓝[<] (rrVStar M)) (𝓝 1) := by
          have h0 : -(∫ t in (rrVStar M / 2)..(rrVStar M), HRate M t) +
              ∫ t in (rrVStar M / 2)..(rrVStar M), HRate M t = 0 := by ring
          rw [← Real.exp_zero, ← h0]
          exact Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add htend_int)
        refine hexp_t.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (show rrVStar M / 2 < rrVStar M by linarith [rrVStar_pos M])] with u hu
        have hu0 : 0 < u := lt_trans (half_pos (rrVStar_pos M)) hu.1
        rw [HStar_eq_exp M hu0 hu.2.le]
        congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (HRate_intervalIntegrable M (half_pos (rrVStar_pos M)) hu0
            (by linarith [(rrVStar_mem_Icc M).2]) (hu.2.le.trans (rrVStar_mem_Icc M).2))
          (HRate_intervalIntegrable M hu0 (rrVStar_pos M)
            (hu.2.le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
        linarith
      · rw [ContinuousWithinAt, HStar_rrVStar]
        exact tendsto_const_nhds.congr'
          (eventually_nhdsWithin_of_forall (fun u hu => (HStar_of_rrVStar_le M (le_of_lt hu)).symm))
    · exact continuousAt_const.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hv_gt) (fun u hu => (HStar_of_rrVStar_le M (le_of_lt hu)).symm))

lemma HStar_hasDerivAt_below_a {v : ℝ} (hv0 : 0 < v) (hva : v < M.a) :
    HasDerivAt (HStar M) (HStar M v * HRate M v) v := by
  have hv_lt : v < rrVStar M := lt_of_lt_of_le hva (rrVStar_mem_Icc M).1
  have hint := HRate_intervalIntegrable M (half_pos hv0) hv0
    (by linarith [hv_lt, (rrVStar_mem_Icc M).2]) (hv_lt.le.trans (rrVStar_mem_Icc M).2)
  have hcont_oo : ContinuousOn (HRate M) (Ioo (v / 2) M.a) :=
    (HRate_continuousOn_below_a M (half_pos hv0)).mono Ioo_subset_Ico_self
  have hcont_at : ContinuousAt (HRate M) v :=
    hcont_oo.continuousAt (Ioo_mem_nhds (by linarith) hva)
  have hsm : StronglyMeasurableAtFilter (HRate M) (𝓝 v) volume :=
    hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo v ⟨by linarith, hva⟩
  have hd_int : HasDerivAt (fun u => ∫ t in (v / 2)..u, HRate M t) (HRate M v) v :=
    intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  have hd_exp : HasDerivAt
      (fun u => Real.exp (-(∫ t in (v / 2)..(rrVStar M), HRate M t) +
        ∫ t in (v / 2)..u, HRate M t))
      (Real.exp (-(∫ t in (v / 2)..(rrVStar M), HRate M t) +
        ∫ t in (v / 2)..v, HRate M t) * HRate M v) v := by
    simpa only [zero_add] using (hd_int.const_add _).exp
  have heq_v : Real.exp (-(∫ t in (v / 2)..(rrVStar M), HRate M t) +
      ∫ t in (v / 2)..v, HRate M t) = HStar M v := by
    rw [HStar_eq_exp M hv0 hv_lt.le]
    congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint
      (HRate_intervalIntegrable M hv0 (rrVStar_pos M)
        (hv_lt.le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
    linarith
  rw [heq_v] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show v / 2 < v by linarith) hv_lt] with u hu
  have hu0 : 0 < u := lt_trans (half_pos hv0) hu.1
  rw [HStar_eq_exp M hu0 hu.2.le]
  congr 1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (HRate_intervalIntegrable M (half_pos hv0) hu0
      (by linarith [(rrVStar_mem_Icc M).2]) (hu.2.le.trans (rrVStar_mem_Icc M).2))
    (HRate_intervalIntegrable M hu0 (rrVStar_pos M)
      (hu.2.le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
  linarith

lemma HStar_hasDerivAt_above_a {v : ℝ} (hva : M.a < v) (hv : v < rrVStar M) :
    HasDerivAt (HStar M) (HStar M v * HRate M v) v := by
  have hv0 : 0 < v := lt_of_le_of_lt M.ha0 hva
  let c := (M.a + v) / 2
  have hc_gt : M.a < c := by dsimp [c]; linarith
  have hc_lt : c < v := by dsimp [c]; linarith
  have hc0 : 0 < c := lt_of_le_of_lt M.ha0 hc_gt
  have hint := HRate_intervalIntegrable M hc0 hv0
    (hc_lt.le.trans (hv.le.trans (rrVStar_mem_Icc M).2)) (hv.le.trans (rrVStar_mem_Icc M).2)
  have hcont_oo : ContinuousOn (HRate M) (Ioo c 1) :=
    (HRate_continuousOn_above_a M hc0 hc_gt.le).mono Ioo_subset_Icc_self
  have hcont_at : ContinuousAt (HRate M) v :=
    hcont_oo.continuousAt (Ioo_mem_nhds hc_lt (lt_of_lt_of_le hv (rrVStar_mem_Icc M).2))
  have hsm : StronglyMeasurableAtFilter (HRate M) (𝓝 v) volume :=
    hcont_oo.stronglyMeasurableAtFilter isOpen_Ioo v ⟨hc_lt, lt_of_lt_of_le hv (rrVStar_mem_Icc M).2⟩
  have hd_int : HasDerivAt (fun u => ∫ t in c..u, HRate M t) (HRate M v) v :=
    intervalIntegral.integral_hasDerivAt_right hint hsm hcont_at
  have hd_exp : HasDerivAt
      (fun u => Real.exp (-(∫ t in c..(rrVStar M), HRate M t) +
        ∫ t in c..u, HRate M t))
      (Real.exp (-(∫ t in c..(rrVStar M), HRate M t) +
        ∫ t in c..v, HRate M t) * HRate M v) v := by
    simpa only [zero_add] using (hd_int.const_add _).exp
  have heq_v : Real.exp (-(∫ t in c..(rrVStar M), HRate M t) +
      ∫ t in c..v, HRate M t) = HStar M v := by
    rw [HStar_eq_exp M hv0 hv.le]
    congr 1
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint
      (HRate_intervalIntegrable M hv0 (rrVStar_pos M)
        (hv.le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
    linarith
  rw [heq_v] at hd_exp
  refine hd_exp.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hc_lt hv] with u hu
  have hu0 : 0 < u := lt_trans hc0 hu.1
  rw [HStar_eq_exp M hu0 hu.2.le]
  congr 1
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (HRate_intervalIntegrable M hc0 hu0
      (hc_lt.le.trans (hv.le.trans (rrVStar_mem_Icc M).2)) (hu.2.le.trans (rrVStar_mem_Icc M).2))
    (HRate_intervalIntegrable M hu0 (rrVStar_pos M)
      (hu.2.le.trans (rrVStar_mem_Icc M).2) (rrVStar_mem_Icc M).2)
  linarith

lemma log_HStar_hasDerivAt {v : ℝ} (hv0 : 0 < v) (hv : v < rrVStar M) (hva : v ≠ M.a) :
    HasDerivAt (fun u => Real.log (HStar M u)) (HRate M v) v := by
  have hd : HasDerivAt (HStar M) (HStar M v * HRate M v) v := by
    rcases lt_or_gt_of_ne hva with hlt | hgt
    · exact HStar_hasDerivAt_below_a M hv0 hlt
    · exact HStar_hasDerivAt_above_a M hgt hv
  have hpos : HStar M v ≠ 0 := (HStar_pos M hv0).ne'
  simpa [mul_div_cancel_left₀ _ hpos] using hd.log hpos

lemma HStar_hasDerivAt_above_rrVStar {v : ℝ} (hv : rrVStar M < v) :
    HasDerivAt (HStar M) 0 v :=
  (hasDerivAt_const v (1 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hv) (fun _ hu => HStar_of_rrVStar_le M (le_of_lt hu)))

lemma HStar_hasDerivAt_of_ne {v : ℝ} (hv0 : 0 < v) (hva : v ≠ M.a) (hvs : v ≠ rrVStar M) :
    HasDerivAt (HStar M) (hStar M v) v := by
  rcases lt_or_gt_of_ne hvs with hlt | hgt
  · have hh : hStar M v = HStar M v * HRate M v := by simp [hStar, hv0, hlt]
    rw [hh]
    rcases lt_or_gt_of_ne hva with hlt_a | hgt_a
    · exact HStar_hasDerivAt_below_a M hv0 hlt_a
    · exact HStar_hasDerivAt_above_a M hgt_a hlt
  · have hh : hStar M v = 0 := by simp [hStar, not_lt.mpr hgt.le]
    rw [hh]
    exact HStar_hasDerivAt_above_rrVStar M hgt

/-- `0 ≤ v * HRate M v ≤ n - 1` on `(0, 1]`. -/
lemma mul_HRate_le {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1) :
    0 ≤ v * HRate M v ∧ v * HRate M v ≤ (M.n : ℝ) - 1 := by
  refine ⟨mul_nonneg hv0.le (HRate_nonneg M v), ?_⟩
  unfold HRate
  rw [mul_max_of_nonneg _ _ hv0.le, mul_zero]
  refine max_le ?_ M.n_sub_one_pos_real.le
  unfold HStarRate
  have hv_ne : v ≠ 0 := hv0.ne'
  have hA_pos : 0 < M.A v := M.A_pos (hv1)
  have hm1_pos : 0 < (M.m : ℝ) - 1 := M.m_sub_one_pos_real
  have hn1_pos : 0 < (M.n : ℝ) - 1 := M.n_sub_one_pos_real
  have hrew : v * (((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) * ((Q M v - v * M.f v) / (v * M.A v))) =
      ((M.n : ℝ) - 1) * ((Q M v - v * M.f v) / (((M.m : ℝ) - 1) * M.A v)) := by
    field_simp
  rw [hrew]
  have hfrac : (Q M v - v * M.f v) / (((M.m : ℝ) - 1) * M.A v) ≤ 1 := by
    rw [div_le_one (mul_pos hm1_pos hA_pos)]
    have hF_nn : 0 ≤ M.F v := (M.F_mem_Icc_Iic (hv1)).1
    have hf_nn : 0 ≤ M.f v := M.f_nonneg_Iic (hv1)
    have hQ_le : Q M v ≤ 1 / (M.m : ℝ) := Q_le_inv_m M (hv1)
    have hA_ge : ((M.m : ℝ) - 1) / (M.m : ℝ) ≤ M.A v := by
      rw [A_eq_one_sub_Q]; have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
      have : ((M.m : ℝ) - 1) / (M.m : ℝ) = 1 - 1 / (M.m : ℝ) := by field_simp
      linarith
    have hm2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
    have h1 : Q M v - v * M.f v ≤ 1 / (M.m : ℝ) := by nlinarith
    have h2 : 1 / (M.m : ℝ) ≤ ((M.m : ℝ) - 1) * (((M.m : ℝ) - 1) / (M.m : ℝ)) := by
      rw [div_le_iff₀ M.m_pos_real]
      have : ((M.m : ℝ) - 1) * (((M.m : ℝ) - 1) / (M.m : ℝ)) * (M.m : ℝ) = ((M.m : ℝ) - 1) ^ 2 := by
        field_simp [M.m_pos_real.ne']
      rw [this]; nlinarith
    have h3 : ((M.m : ℝ) - 1) * (((M.m : ℝ) - 1) / (M.m : ℝ)) ≤ ((M.m : ℝ) - 1) * M.A v :=
      mul_le_mul_of_nonneg_left hA_ge hm1_pos.le
    linarith
  nlinarith

/-- `v * hStar M v` is bounded and integrable on `[0, 1]`, and `v * HStar M v` is its
indefinite integral with `HStar M v + v * hStar M v`. -/
lemma mul_hStar_intervalIntegrable {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => t * hStar M t) volume u v := by
  suffices h : IntervalIntegrable (fun t => t * hStar M t) volume 0 1 by
    exact h.mono_set (by
      rw [uIcc_of_le zero_le_one]
      exact uIcc_subset_Icc hu hv)
  -- Split `[0, 1]` at `M.a` and `rrVStar M`
  have h_below_a : IntervalIntegrable (fun t => t * hStar M t) volume 0 M.a := by
    have hc : ContinuousOn (fun t => HStar M t * (((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2)) (Icc 0 M.a) :=
      (HStar_continuous M).continuousOn.mul continuousOn_const
    refine (hc.intervalIntegrable_of_Icc M.ha0).congr_ae ?_
    change ∀ᵐ t ∂(volume.restrict (uIoc 0 M.a)), _ = t * hStar M t
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ M.a := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le M.ha0] at hmem
    have hta : t < M.a := lt_of_le_of_ne hmem.2 ht
    have htvs : t < rrVStar M := lt_of_lt_of_le hta (rrVStar_mem_Icc M).1
    simp only [hStar, hmem.1, htvs, and_self, ↓reduceIte, HRate_below_a M hmem.1 hta]
    field_simp [hmem.1.ne']
  have h_a_rrVStar : IntervalIntegrable (fun t => t * hStar M t) volume M.a (rrVStar M) := by
    let g : ℝ → ℝ := fun t => HStar M t * max (((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) *
      ((Q M t - t * M.f t) / M.A t)) 0
    have hc : ContinuousOn g (Icc M.a (rrVStar M)) := by
      dsimp only [g]
      have hsub : Icc M.a (rrVStar M) ⊆ Iic (1 : ℝ) :=
        fun _ ht => ht.2.trans (rrVStar_mem_Icc M).2
      have hnum : ContinuousOn (fun t => Q M t - t * M.f t) (Icc M.a (rrVStar M)) :=
        ((Q_continuousOn_Iic M).mono hsub).sub
          (continuousOn_id.mul (M.hf_cont.mono (Icc_subset_Icc_right (rrVStar_mem_Icc M).2)))
      have hden : ContinuousOn M.A (Icc M.a (rrVStar M)) :=
        (M.A_continuousOn_Iic).mono hsub
      exact (HStar_continuous M).continuousOn.mul
        ((continuousOn_const.mul (hnum.div hden
          (fun t ht => (M.A_pos (ht.2.trans (rrVStar_mem_Icc M).2)).ne'))).sup continuousOn_const)
    refine (hc.intervalIntegrable_of_Icc (rrVStar_mem_Icc M).1).congr_ae ?_
    change ∀ᵐ t ∂(volume.restrict (uIoc M.a (rrVStar M))), g t = t * hStar M t
    rw [ae_restrict_iff' measurableSet_uIoc]
    have hne : ∀ᵐ t ∂volume, t ≠ rrVStar M := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t ht hmem
    rw [uIoc_of_le (rrVStar_mem_Icc M).1] at hmem
    have ht0 : 0 < t := lt_of_le_of_lt M.ha0 hmem.1
    have htvs : t < rrVStar M := lt_of_le_of_ne hmem.2 ht
    simp only [g, hStar, ht0, htvs, and_self, ↓reduceIte, HRate]
    rw [show t * (HStar M t * max (HStarRate M t) 0) = HStar M t * (t * max (HStarRate M t) 0) by ring,
      mul_max_of_nonneg _ _ ht0.le, mul_zero]
    congr 2
    unfold HStarRate
    field_simp [ht0.ne']
  have h_above_rrVStar : IntervalIntegrable (fun t => t * hStar M t) volume (rrVStar M) 1 := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    change ∀ᵐ t ∂(volume.restrict (uIoc (rrVStar M) 1)), (0 : ℝ) = t * hStar M t
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t hmem => ?_
    rw [uIoc_of_le (rrVStar_mem_Icc M).2] at hmem
    simp [hStar, not_lt.mpr hmem.1.le]
  exact (h_below_a.trans h_a_rrVStar).trans h_above_rrVStar

lemma mul_HStar_sub {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    v * HStar M v = ∫ t in (0 : ℝ)..v, (HStar M t + t * hStar M t) := by
  have hint : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun t => HStar M t + t * hStar M t) volume x y := by
    intro x y hx hy
    exact ((HStar_continuous M).continuousOn.intervalIntegrable).add
      (mul_hStar_intervalIntegrable M hx hy)
  have hftc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 →
      (∀ t ∈ Ioo x y, t ≠ M.a ∧ t ≠ rrVStar M) →
      y * HStar M y - x * HStar M x = ∫ t in x..y, (HStar M t + t * hStar M t) := by
    intro x y hx hxy hy hne
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      ((continuous_id.mul (HStar_continuous M)).continuousOn)
      (fun t ht => ?_) (hint x y ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩)).symm
    have ht0 : 0 < t := lt_of_le_of_lt hx ht.1
    have hd := (hasDerivAt_id t).mul (HStar_hasDerivAt_of_ne M ht0 (hne t ht).1 (hne t ht).2)
    simpa only [one_mul, id_eq] using hd
  have hpiece : ∀ w ∈ Icc (0 : ℝ) 1,
      w * HStar M w - 0 * HStar M 0 = ∫ t in (0 : ℝ)..w, (HStar M t + t * hStar M t) := by
    intro w hw
    rcases le_total w M.a with hwa | hwa
    · exact hftc 0 w le_rfl hw.1 hw.2 (fun t ht =>
        ⟨(lt_of_lt_of_le ht.2 hwa).ne, (lt_of_lt_of_le ht.2 (hwa.trans (rrVStar_mem_Icc M).1)).ne⟩)
    · have h1 := hftc 0 M.a le_rfl M.ha0 M.ha1.le (fun t ht =>
        ⟨ht.2.ne, (lt_of_lt_of_le ht.2 (rrVStar_mem_Icc M).1).ne⟩)
      rcases le_total w (rrVStar M) with hwv | hwv
      · have h2 := hftc M.a w M.ha0 hwa hw.2 (fun t ht =>
          ⟨ht.1.ne', (lt_of_lt_of_le ht.2 hwv).ne⟩)
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint 0 M.a ⟨le_rfl, zero_le_one⟩ ⟨M.ha0, M.ha1.le⟩)
          (hint M.a w ⟨M.ha0, M.ha1.le⟩ hw)
        linarith
      · have h2 := hftc M.a (rrVStar M) M.ha0 (rrVStar_mem_Icc M).1 (rrVStar_mem_Icc M).2 (fun t ht =>
          ⟨ht.1.ne', ht.2.ne⟩)
        have h3 := hftc (rrVStar M) w (rrVStar_pos M).le hwv hw.2 (fun t ht =>
          ⟨(lt_of_le_of_lt (rrVStar_mem_Icc M).1 ht.1).ne', ht.1.ne'⟩)
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals
          (hint 0 M.a ⟨le_rfl, zero_le_one⟩ ⟨M.ha0, M.ha1.le⟩)
          (hint M.a (rrVStar M) ⟨M.ha0, M.ha1.le⟩ ⟨(rrVStar_pos M).le, (rrVStar_mem_Icc M).2⟩)
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals
          (hint 0 (rrVStar M) ⟨le_rfl, zero_le_one⟩ ⟨(rrVStar_pos M).le, (rrVStar_mem_Icc M).2⟩)
          (hint (rrVStar M) w ⟨(rrVStar_pos M).le, (rrVStar_mem_Icc M).2⟩ hw)
        linarith
  simpa only [zero_mul, sub_zero] using hpiece v hv

end HStarDef

/-! ### Part 2: Random-Reserve Auction `SPA(H)`, Visit Subgame, and Step 0 -/

section RandomReserveSubgame

variable (M : Market)

/-- Interim winning probability `x_j(v) = H(v) F_j(v)^(n - 1)` under random-reserve auction `SPA(H)`. -/
noncomputable def rrAlloc (H Fj : ℝ → ℝ) (v : ℝ) : ℝ :=
  H v * (Fj v) ^ (M.n - 1)

/-- Interim buyer surplus `s_j(v) = ∫_0^v x_j(u) du` under `SPA(H)`. -/
noncomputable def rrSurplus (H Fj : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..v, rrAlloc M H Fj u

/-- Expected payment `p_j(v) = v x_j(v) - s_j(v)` under `SPA(H)`. -/
noncomputable def rrPayment (H Fj : ℝ → ℝ) (v : ℝ) : ℝ :=
  v * rrAlloc M H Fj v - rrSurplus M H Fj v

/-- Seller `j`'s expected revenue `R_j = n ∫_a^1 p_j(v) θ_j(v) f(v) dv` under `SPA(H)`. -/
noncomputable def rrSellerRev (H : ℝ → ℝ) (θ : VisitStrategy M) (j : Fin M.m) : ℝ :=
  (M.n : ℝ) * ∫ v in M.a..1, rrPayment M H (effDist M θ j) v * θ.θ j v * M.f v

/-- Stage-2 sequential rationality when all `m` sellers post `SPA(H)`. -/
def IsSR_RR_Sym (H : ℝ → ℝ) (θ : VisitStrategy M) : Prop :=
  ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
    ∀ j k : Fin M.m, 0 < θ.θ j v →
      rrSurplus M H (effDist M θ k) v ≤ rrSurplus M H (effDist M θ j) v

/-- Stage-2 sequential rationality when seller `0` posts an arbitrary `AnonymousBICMech M`
and all `m - 1` rivals `j ≠ 0` post `SPA(H)`. -/
def IsSR_BIC_RR (H : ℝ → ℝ) (B : AnonymousBICMech M) : Prop :=
  ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
    (0 < B.θ.θ 0 v → ∀ k : Fin M.m, k ≠ 0 →
      rrSurplus M H (effDist M B.θ k) v ≤ B.s1 v) ∧
    (∀ j : Fin M.m, j ≠ 0 → 0 < B.θ.θ j v →
      B.s1 v ≤ rrSurplus M H (effDist M B.θ j) v ∧
      ∀ k : Fin M.m, k ≠ 0 →
        rrSurplus M H (effDist M B.θ k) v ≤ rrSurplus M H (effDist M B.θ j) v)

lemma rrAlloc_continuousOn {H Fj : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    (hF : ContinuousOn Fj (Icc 0 1)) : ContinuousOn (rrAlloc M H Fj) (Icc 0 1) :=
  hH.mul (hF.pow (M.n - 1))

lemma rrSurplus_zero (H Fj : ℝ → ℝ) : rrSurplus M H Fj 0 = 0 := by
  simp [rrSurplus]

lemma rrSurplus_continuousOn {H Fj : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    (hF : ContinuousOn Fj (Icc 0 1)) : ContinuousOn (rrSurplus M H Fj) (Icc 0 1) := by
  have hint : IntegrableOn (rrAlloc M H Fj) (uIcc (0 : ℝ) 1) volume := by
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      ((rrAlloc_continuousOn M hH hF).intervalIntegrable_of_Icc zero_le_one)
  unfold rrSurplus
  simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hint

lemma rrSurplus_sub {H Fj : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    (hF : ContinuousOn Fj (Icc 0 1)) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    rrSurplus M H Fj v - rrSurplus M H Fj u = ∫ t in u..v, rrAlloc M H Fj t := by
  have hint : IntervalIntegrable (rrAlloc M H Fj) volume 0 1 :=
    (rrAlloc_continuousOn M hH hF).intervalIntegrable_of_Icc zero_le_one
  have h1 : IntervalIntegrable (rrAlloc M H Fj) volume 0 u :=
    hint.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hu)
  have h2 : IntervalIntegrable (rrAlloc M H Fj) volume u v :=
    hint.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hu hv)
  unfold rrSurplus
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

lemma rrSurplus_hasDerivAt {H Fj : ℝ → ℝ} (hH : ContinuousOn H (Icc 0 1))
    (hF : ContinuousOn Fj (Icc 0 1)) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (rrSurplus M H Fj) (rrAlloc M H Fj v) v := by
  have hc := rrAlloc_continuousOn M hH hF
  have hint : IntervalIntegrable (rrAlloc M H Fj) volume 0 v :=
    ((hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one).mono_set
      (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨hv.1.le, hv.2.le⟩))
  have hoo : ContinuousOn (rrAlloc M H Fj) (Ioo 0 1) := hc.mono Ioo_subset_Icc_self
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hoo.stronglyMeasurableAtFilter isOpen_Ioo v hv)
    (hoo.continuousAt (Ioo_mem_nhds hv.1 hv.2))

/-- Pairwise symmetry helper for any two sellers `j, k` posting `SPA(H)` with `H` continuous
on `[0, 1]` and strictly positive on `(0, 1]`. -/
private lemma rr_pair_symmetry {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc 0 1))
    (hH_pos : ∀ v ∈ Ioc (0 : ℝ) 1, 0 < H v) (θ : VisitStrategy M) (j k : Fin M.m)
    (hSR_pair : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)),
      (0 < θ.θ j v → rrSurplus M H (effDist M θ k) v ≤ rrSurplus M H (effDist M θ j) v) ∧
      (0 < θ.θ k v → rrSurplus M H (effDist M θ j) v ≤ rrSurplus M H (effDist M θ k) v)) :
    ∀ v ∈ Icc (0 : ℝ) 1, effDist M θ j v = effDist M θ k v := by
  let Fj := effDist M θ j
  let Fk := effDist M θ k
  let sj := rrSurplus M H Fj
  let sk := rrSurplus M H Fk
  let D : ℝ → ℝ := fun v => Fj v - Fk v
  let S : ℝ → ℝ := fun v => sj v - sk v
  have hFj_cont : ContinuousOn Fj (Icc 0 1) := (effDist_continuousOn θ j).mono Icc_subset_Iic_self
  have hFk_cont : ContinuousOn Fk (Icc 0 1) := (effDist_continuousOn θ k).mono Icc_subset_Iic_self
  have hD_cont : ContinuousOn D (Icc 0 1) := hFj_cont.sub hFk_cont
  have hS_cont : ContinuousOn S (Icc 0 1) :=
    (rrSurplus_continuousOn M hH_cont hFj_cont).sub (rrSurplus_continuousOn M hH_cont hFk_cont)
  have hD_int : IntervalIntegrable (fun v => (θ.θ j v - θ.θ k v) * M.f v) volume 0 1 :=
    ((θ.mul_f_intervalIntegrable j zero_le_one le_rfl).sub
      (θ.mul_f_intervalIntegrable k zero_le_one le_rfl)).congr (fun v _ => by ring)
  have hS_int : IntervalIntegrable (fun v => H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) volume 0 1 :=
    (hH_cont.mul ((hFj_cont.pow (M.n - 1)).sub (hFk_cont.pow (M.n - 1)))).intervalIntegrable_of_Icc zero_le_one
  have hD_eq : ∀ v ∈ Icc (0 : ℝ) 1, D v - D 0 = ∫ u in (0 : ℝ)..v, (θ.θ j u - θ.θ k u) * M.f u := by
    intro v hv
    have h1 := effDist_sub θ j zero_le_one hv.2
    have h2 := effDist_sub θ k zero_le_one hv.2
    have h3 := intervalIntegral.integral_sub (θ.mul_f_intervalIntegrable j zero_le_one hv.2)
      (θ.mul_f_intervalIntegrable k zero_le_one hv.2)
    have h4 : ∫ u in (0 : ℝ)..v, (θ.θ j u * M.f u - θ.θ k u * M.f u) =
        ∫ u in (0 : ℝ)..v, (θ.θ j u - θ.θ k u) * M.f u :=
      intervalIntegral.integral_congr (fun u _ => by ring)
    dsimp only [D, Fj, Fk]; linarith
  have hS_0 : S 0 = 0 := by simp [S, sj, sk, rrSurplus_zero]
  have hS_eq : ∀ v ∈ Icc (0 : ℝ) 1,
      S v - S 0 = ∫ u in (0 : ℝ)..v, H u * ((Fj u) ^ (M.n - 1) - (Fk u) ^ (M.n - 1)) := by
    intro v hv
    rw [hS_0, sub_zero]
    dsimp only [S, sj, sk, rrSurplus]
    rw [← intervalIntegral.integral_sub
      (((rrAlloc_continuousOn M hH_cont hFj_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one).mono_set
        (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hv))
      (((rrAlloc_continuousOn M hH_cont hFk_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one).mono_set
        (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hv))]
    exact intervalIntegral.integral_congr (fun u _ => by dsimp only [rrAlloc]; ring)
  have hibp := vs_indef_integral_mul_sub zero_le_one hD_int hS_int hD_cont hS_cont hD_eq hS_eq
  have hD1 : D 1 = 0 := by simp [D, Fj, Fk, vs_effDist_one]
  rw [hD1, hS_0, zero_mul, mul_zero, sub_self] at hibp
  have hi1 : IntervalIntegrable (fun v => (θ.θ j v - θ.θ k v) * M.f v * S v) volume 0 1 :=
    hD_int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hS_cont)
  have hi2 : IntervalIntegrable (fun v => D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)))) volume 0 1 :=
    hS_int.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact hD_cont)
  rw [intervalIntegral.integral_add hi1 hi2] at hibp
  have hterm1_nn : 0 ≤ ∫ v in (0 : ℝ)..1, (θ.θ j v - θ.θ k v) * M.f v * S v := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    have hSR_ae := (ae_restrict_iff' measurableSet_Icc).mp hSR_pair
    filter_upwards [hSR_ae] with v hvSR hv_ioc
    by_cases hva : v < M.a
    · rw [M.hf_below v hva, mul_zero, zero_mul]
    · push Not at hva
      have hv_icc : v ∈ Icc M.a 1 := ⟨hva, hv_ioc.2⟩
      have hsr_v := hvSR hv_icc
      have hf_nn : 0 ≤ M.f v := M.f_nonneg_Iic hv_ioc.2
      have h1 : 0 ≤ (θ.θ j v - θ.θ k v) * S v := by
        rcases lt_trichotomy (sj v) (sk v) with hlt | heq | hgt
        · have hj0 : θ.θ j v = 0 := by
            by_contra hne
            have hle := hsr_v.1 (lt_of_le_of_ne (θ.hnonneg j v) (Ne.symm hne))
            linarith
          have hkn : 0 ≤ θ.θ k v := θ.hnonneg k v
          dsimp only [S]; rw [hj0]; nlinarith
        · dsimp only [S]; rw [heq, sub_self, mul_zero]
        · have hk0 : θ.θ k v = 0 := by
            by_contra hne
            have hle := hsr_v.2 (lt_of_le_of_ne (θ.hnonneg k v) (Ne.symm hne))
            linarith
          have hjn : 0 ≤ θ.θ j v := θ.hnonneg j v
          dsimp only [S]; rw [hk0]; nlinarith
      have hrew : (θ.θ j v - θ.θ k v) * M.f v * S v = ((θ.θ j v - θ.θ k v) * S v) * M.f v := by ring
      rw [hrew]; exact mul_nonneg h1 hf_nn
  have hH_nn : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ H v := by
    intro v hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · have htend : Tendsto H (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (H 0)) :=
        (hH_cont 0 hv).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
      have hne : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => (hH_pos u hu).le)
    · exact (hH_pos v ⟨hv0, hv.2⟩).le
  have hprod_nn : ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) := by
    intro v hv
    have h1 : 0 ≤ Fj v := effDist_nonneg θ j hv.2
    have h2 : 0 ≤ Fk v := effDist_nonneg θ k hv.2
    have hrew : D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) =
        H v * (D v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) := by ring
    rw [hrew]
    refine mul_nonneg (hH_nn v hv) ?_
    dsimp only [D]
    rcases le_total (Fj v) (Fk v) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
        (sub_nonpos.mpr (pow_le_pow_left₀ h1 hle (M.n - 1)))
    · exact mul_nonneg (sub_nonneg.mpr hle)
        (sub_nonneg.mpr (pow_le_pow_left₀ h2 hle (M.n - 1)))
  have hprod_cont : ContinuousOn (fun v => D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1)))) (Icc 0 1) :=
    hD_cont.mul (hH_cont.mul ((hFj_cont.pow (M.n - 1)).sub (hFk_cont.pow (M.n - 1))))
  have hterm2_nn : 0 ≤ ∫ v in (0 : ℝ)..1, D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) :=
    intervalIntegral.integral_nonneg zero_le_one hprod_nn
  have hterm2_zero : ∫ v in (0 : ℝ)..1, D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) = 0 := by linarith
  have hpos_eq : ∀ v ∈ Ioc (0 : ℝ) 1, Fj v = Fk v := by
    intro v hv
    by_contra hne
    have hpos_v : 0 < D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) := by
      have hn1 : M.n - 1 ≠ 0 := by have := M.hn; omega
      have h1 : 0 ≤ Fj v := effDist_nonneg θ j hv.2
      have h2 : 0 ≤ Fk v := effDist_nonneg θ k hv.2
      have hrew : D v * (H v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) =
          H v * (D v * ((Fj v) ^ (M.n - 1) - (Fk v) ^ (M.n - 1))) := by ring
      rw [hrew]
      refine mul_pos (hH_pos v hv) ?_
      dsimp only [D]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr (pow_lt_pow_left₀ hlt h1 hn1))
      · exact mul_pos (sub_pos.mpr hgt) (sub_pos.mpr (pow_lt_pow_left₀ hgt h2 hn1))
    have hpos_int : 0 < ∫ u in (0 : ℝ)..1, D u * (H u * ((Fj u) ^ (M.n - 1) - (Fk u) ^ (M.n - 1))) :=
      intervalIntegral.integral_pos zero_lt_one hprod_cont (fun u hu => hprod_nn u ⟨hu.1.le, hu.2⟩)
        ⟨v, ⟨hv.1.le, hv.2⟩, hpos_v⟩
    linarith
  intro v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · -- At `v = 0`, use continuity from `(0, 1]`
    have hne : (𝓝[Ioc (0 : ℝ) 1] (0 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; exact left_mem_Icc.mpr zero_le_one)
    have ht1 : Tendsto Fj (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (Fj 0)) :=
      (hFj_cont 0 hv).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
    have ht2 : Tendsto Fk (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 (Fk 0)) :=
      (hFk_cont 0 hv).mono_left (nhdsWithin_mono 0 Ioc_subset_Icc_self)
    exact tendsto_nhds_unique ht1 (ht2.congr' (eventually_nhdsWithin_of_forall fun u hu => (hpos_eq u hu).symm))
  · exact hpos_eq v ⟨hv0, hv.2⟩

/-- **Step 0(a) (Rival Symmetry)**: Against `m - 1` rivals posting `SPA(H)` (with `H` continuous
on `[0, 1]` and positive on `(0, 1]`), every SR continuation for an arbitrary `AnonymousBICMech`
deviation has all rivals sharing the common effective distribution `FrivOf M (effDist M B.θ 0)`
on `[0, 1]`. -/
theorem randomReserve_rival_symmetry {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc 0 1))
    (hH_pos : ∀ v ∈ Ioc (0 : ℝ) 1, 0 < H v) (B : AnonymousBICMech M)
    (hSR : IsSR_BIC_RR M H B) :
    ∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc (0 : ℝ) 1,
      effDist M B.θ j v = FrivOf M (effDist M B.θ 0) v := by
  have hpair : ∀ j k : Fin M.m, j ≠ 0 → k ≠ 0 → ∀ v ∈ Icc (0 : ℝ) 1,
      effDist M B.θ j v = effDist M B.θ k v := by
    intro j k hj hk
    refine rr_pair_symmetry M hH_cont hH_pos B.θ j k ?_
    filter_upwards [hSR] with v hv
    exact ⟨fun h => (hv.2 j hj h).2 k hk, fun h => (hv.2 k hk h).2 j hj⟩
  intro j hj v hv
  have hsum := effDist_sum_one_sub B.θ hv.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))] at hsum
  have hriv_sum : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M B.θ k v) =
      ((M.m : ℝ) - 1) * (1 - effDist M B.θ j v) := by
    have hcongr : ∑ k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M B.θ k v) =
        ∑ _k ∈ Finset.univ.erase (0 : Fin M.m), (1 - effDist M B.θ j v) :=
      Finset.sum_congr rfl (fun k hk => by rw [hpair k j (Finset.ne_of_mem_erase hk) hj v hv])
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by have := M.hm; omega : 1 ≤ M.m), Nat.cast_one]
  rw [hriv_sum] at hsum
  unfold FrivOf
  have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
  field_simp [hm1]
  linarith

/-- **Step 0(b) (On-Path Symmetry)**: When all `m` sellers post `SPA(H)` (with `H` continuous
on `[0, 1]` and positive on `(0, 1]`), every SR visit strategy satisfies `F_j = M.A` (equivalently
`1 - F_j = Q M`) on `[0, 1]` for all `j : Fin M.m`. -/
theorem randomReserve_onPath_sym {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Icc 0 1))
    (hH_pos : ∀ v ∈ Ioc (0 : ℝ) 1, 0 < H v) (θ : VisitStrategy M)
    (hSR : IsSR_RR_Sym M H θ) :
    ∀ j : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1, effDist M θ j v = M.A v := by
  have hpair : ∀ j k : Fin M.m, ∀ v ∈ Icc (0 : ℝ) 1, effDist M θ j v = effDist M θ k v := by
    intro j k
    refine rr_pair_symmetry M hH_cont hH_pos θ j k ?_
    filter_upwards [hSR] with v hv
    exact ⟨fun h => hv j k h, fun h => hv k j h⟩
  intro j v hv
  have hsum := effDist_sum_one_sub θ hv.2
  have hcongr : ∑ k : Fin M.m, (1 - effDist M θ k v) = (M.m : ℝ) * (1 - effDist M θ j v) := by
    have : ∑ k : Fin M.m, (1 - effDist M θ k v) = ∑ _k : Fin M.m, (1 - effDist M θ j v) :=
      Finset.sum_congr rfl (fun k _ => by rw [hpair k j v hv])
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcongr] at hsum
  unfold Market.A
  have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
  field_simp [hm]
  linarith

/-! ### Border's Inequality & Surplus Selection for `0 ≤ M.a` (including `M.a = 0`) -/

/-- For any `t ∈ (0, 1]` with `M.a ≤ t`, `bicEffMeasure M θ (Iio t) = ENNReal.ofReal (effDist M θ 0 t)`
without requiring `0 < M.a` (only `0 < t`). -/
lemma bicEffMeasure_apply_Iio_of_pos (θ : VisitStrategy M) {t : ℝ}
    (ht0 : 0 < t) (ht : t ∈ Icc M.a 1) :
    bicEffMeasure M θ (Iio t) = ENNReal.ofReal (effDist M θ 0 t) := by
  unfold bicEffMeasure
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' (0 : ℝ) measurableSet_Iio,
    Set.indicator_of_mem (show (0 : ℝ) ∈ Iio t from ht0),
    Pi.one_apply, mul_one, withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have hinter : Iio t ∩ Icc M.a 1 = Ico M.a t := by
    ext u; simp only [mem_inter_iff, mem_Iio, mem_Icc, mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.le.trans ht.2⟩⟩
  rw [hinter]
  have hcongr : ∫⁻ u in Ico M.a t, bicDensity M θ u ∂volume =
      ∫⁻ u in Ico M.a t, ENNReal.ofReal (θ.θ 0 u * M.f u) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ico (fun u hu => ?_)
    have hu_icc : u ∈ Icc M.a 1 := ⟨hu.1, hu.2.le.trans ht.2⟩
    simp only [bicDensity, Set.indicator_of_mem hu_icc]
    have hfext : M.f (max M.a (min 1 u)) = M.f u := by
      simp only [min_eq_right hu_icc.2, max_eq_right hu_icc.1]
    exact congrArg (fun x => ENNReal.ofReal (θ.θ 0 u * x)) hfext
  rw [hcongr]
  have hint_on : IntegrableOn (fun u => θ.θ 0 u * M.f u) (Ico M.a t) volume :=
    (visit_mul_f_integrableOn M θ 0).mono_set (fun u hu => ⟨hu.1, hu.2.le.trans ht.2⟩)
  have hnn : 0 ≤ᵐ[volume.restrict (Ico M.a t)] (fun u => θ.θ 0 u * M.f u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    exact mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic (hu.2.le.trans ht.2))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
  have hsub := effDist_sub θ 0 M.ha1.le ht.2
  have hF1a_nn : 0 ≤ effDist M θ 0 M.a := effDist_nonneg θ 0 M.ha1.le
  have hdiff_nn : 0 ≤ ∫ u in M.a..t, θ.θ 0 u * M.f u :=
    intervalIntegral.integral_nonneg ht.1 (fun u hu => mul_nonneg (θ.hnonneg 0 u) (M.f_nonneg_Iic (hu.2.trans ht.2)))
  rw [← ENNReal.ofReal_add hF1a_nn hdiff_nn]
  congr 1; linarith

/-- Helper: `x1_eq = x1` a.e. on active visitors, and `B.sellerRev` representation, for all `0 ≤ M.a`. -/
lemma bic_x1_eq_ae_and_rev (B : AnonymousBICMech M) :
    (∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 < B.θ.θ 0 v → B.x1_eq v = B.x1 v) ∧
    B.sellerRev = (M.n : ℝ) * ∫ v in M.a..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v := by
  have hae_diff : ∀ᵐ v ∂volume, HasDerivAt B.s1 (B.x1 v) v := by
    filter_upwards [compl_mem_ae_iff.mpr (B.countable_not_hasDerivAt_s1.measure_zero volume)] with v hv
    exact of_not_not hv
  have hne_a : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
  have hne_1 : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hae_eq : ∀ᵐ v ∂(volume.restrict (Icc M.a 1)), 0 < B.θ.θ 0 v → B.x1_eq v = B.x1 v := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hopt := (ae_restrict_iff' measurableSet_Icc).mp B.hBIC_opt
    filter_upwards [hae_diff, hne_a, hne_1, hopt] with v hv_diff hva hv1 hv_opt hv_mem hpos
    have hv_oo : v ∈ Ioo M.a 1 := ⟨lt_of_le_of_ne hv_mem.1 (Ne.symm hva), lt_of_le_of_ne hv_mem.2 hv1⟩
    have hopt_v : v * B.x1_eq v - B.p1_eq v = B.s1 v := hv_opt hv_mem hpos
    have hsubg : ∀ u ∈ Icc M.a 1, (u - v) * B.x1_eq v ≤ B.s1 u - B.s1 v := by
      intro u hu
      have hub := B.hBIC_ub v hv_mem u hu
      change u * B.x1_eq v - B.p1_eq v ≤ B.s1 u at hub
      linarith
    have hle : B.x1_eq v ≤ B.x1 v := by
      have htend := (hasDerivAt_iff_tendsto_slope.mp hv_diff).mono_left
        (nhdsWithin_mono v (show Ioo v 1 ⊆ ({v}ᶜ : Set ℝ) from fun u hu => ne_of_gt hu.1))
      have : (𝓝[Ioo v 1] v).NeBot := left_nhdsWithin_Ioo_neBot hv_oo.2
      refine ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => ?_)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hu.1)]
      linarith [hsubg u ⟨hv_mem.1.trans hu.1.le, hu.2.le⟩]
    have hge : B.x1 v ≤ B.x1_eq v := by
      have htend := (hasDerivAt_iff_tendsto_slope.mp hv_diff).mono_left
        (nhdsWithin_mono v (show Ioo M.a v ⊆ ({v}ᶜ : Set ℝ) from fun u hu => ne_of_lt hu.2))
      have : (𝓝[Ioo M.a v] v).NeBot := right_nhdsWithin_Ioo_neBot hv_oo.1
      refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu => ?_)
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hu.2)]
      linarith [hsubg u ⟨hu.1.le, hu.2.le.trans hv_mem.2⟩]
    exact le_antisymm hle hge
  refine ⟨hae_eq, ?_⟩
  unfold AnonymousBICMech.sellerRev
  congr 1
  rw [intervalIntegral.integral_of_le M.ha1.le, intervalIntegral.integral_of_le M.ha1.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [B.hBIC_opt, hae_eq] with v hv_opt hv_eq
  rcases eq_or_lt_of_le (B.θ.hnonneg 0 v) with h0 | hpos
  · simp [← h0]
  · have h1 : v * B.x1_eq v - B.p1_eq v = B.s1 v := hv_opt hpos
    have h2 : B.x1_eq v = B.x1 v := hv_eq hpos
    rw [h2] at h1
    have hp : B.p1_eq v = v * B.x1 v - B.s1 v := by linarith
    rw [hp]

/-- Helper: marginalizing coordinate `i` out of an i.i.d. product probability measure. -/
private lemma rr_lintegral_pi_eq_update {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (i : Fin n) {g : (Fin n → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ v : Fin n → ℝ, g v ∂(Measure.pi (fun _ : Fin n => μ)) =
      ∫⁻ u : ℝ, (∫⁻ v : Fin n → ℝ, g (Function.update v i u) ∂(Measure.pi (fun _ : Fin n => μ))) ∂μ := by
  cases n with
  | zero => exact i.elim0
  | succ k =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
    let ν := Measure.pi (fun _ : Fin (k + 1) => μ)
    let ν' := Measure.pi (fun _ : Fin k => μ)
    have hmp : MeasurePreserving e ν (μ.prod ν') :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) i
    have hmp_symm : MeasurePreserving e.symm (μ.prod ν') ν := hmp.symm e
    have hupd_eq : ∀ (a u : ℝ) (w : Fin k → ℝ),
        Function.update (e.symm (a, w)) i u = e.symm (u, w) := by
      intro a u w; ext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
        exact (Fin.insertNth_apply_same (α := fun _ : Fin (k + 1) => ℝ) j u w).symm
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Function.update_of_ne hj]
        change Fin.insertNth (α := fun _ : Fin (k + 1) => ℝ) i a w (i.succAbove l) =
          Fin.insertNth (α := fun _ : Fin (k + 1) => ℝ) i u w (i.succAbove l)
        simp only [Fin.insertNth_apply_succAbove]
    have hLHS : ∫⁻ v, g v ∂ν = ∫⁻ u, (∫⁻ w, g (e.symm (u, w)) ∂ν') ∂μ := by
      rw [← hmp_symm.lintegral_comp hg]
      exact lintegral_prod (fun p => g (e.symm p)) (hg.comp e.symm.measurable).aemeasurable
    rw [hLHS]
    congr 1; ext u
    have hmeas_upd : Measurable (fun v : Fin (k + 1) → ℝ => g (Function.update v i u)) := by
      refine hg.comp ?_; rw [measurable_pi_iff]; intro j
      by_cases hj : j = i
      · subst hj; simpa only [Function.update_self] using measurable_const
      · have : (fun v : Fin (k + 1) → ℝ => Function.update v i u j) = fun v => v j :=
          funext fun v => Function.update_of_ne hj _ _
        rw [this]; exact measurable_pi_apply j
    rw [← hmp_symm.lintegral_comp hmeas_upd]
    have hcongr : (fun p : ℝ × (Fin k → ℝ) => g (Function.update (e.symm p) i u)) =
        fun p => g (e.symm (u, p.2)) := by
      ext ⟨a, w⟩; exact congrArg g (hupd_eq a u w)
    rw [hcongr, lintegral_prod (fun p : ℝ × (Fin k → ℝ) => g (e.symm (u, p.2)))
      ((hg.comp e.symm.measurable).comp (measurable_const.prodMk measurable_snd)).aemeasurable]
    dsimp only; rw [lintegral_const, measure_univ, mul_one]

/-- Border's inequality for `B.x1` at any `t ∈ [M.a, 1]` with `0 < t` (works even when `M.a = 0`). -/
lemma bic_border_of_pos (B : AnonymousBICMech M) {t : ℝ} (ht0 : 0 < t) (ht : t ∈ Icc M.a 1) :
    ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) ≤ (1 - (effDist M B.θ 0 t) ^ M.n) / (M.n : ℝ) := by
  have hcongr : ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) =
      ∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u) := by
    rw [intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_of_le ht.2,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    refine integral_congr_ae ?_
    change ∀ᵐ u ∂(volume.restrict (Icc t 1)),
      B.x1 u * (B.θ.θ 0 u * M.f u) = B.x1_eq u * (B.θ.θ 0 u * M.f u)
    have hsub_ae := (ae_restrict_iff' measurableSet_Icc).mp (bic_x1_eq_ae_and_rev M B).1
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hsub_ae] with u hu hu_mem
    rcases eq_or_lt_of_le (B.θ.hnonneg 0 u) with h0 | hpos
    · simp [← h0]
    · rw [hu ⟨ht.1.trans hu_mem.1, hu_mem.2⟩ hpos]
  rw [hcongr]
  have : IsProbabilityMeasure (bicEffMeasure M B.θ) := bicEffMeasure_isProbabilityMeasure M B.θ
  have : IsProbabilityMeasure (bicProdMeasure M B.θ) := by unfold bicProdMeasure; infer_instance
  let μ₁ := bicEffMeasure M B.θ
  let μn := bicProdMeasure M B.θ
  have hmeas_upd : ∀ (i : Fin M.n) (u : ℝ),
      Measurable (fun v : Fin M.n → ℝ => Function.update v i u) := by
    intro i u; rw [measurable_pi_iff]; intro j
    by_cases hj : j = i
    · subst hj; simpa only [Function.update_self] using measurable_const
    · have : (fun v : Fin M.n → ℝ => Function.update v i u j) = fun v => v j :=
        funext fun v => Function.update_of_ne hj _ _
      rw [this]; exact measurable_pi_apply j
  have hanon_int : ∀ (i : Fin M.n) (u : ℝ),
      ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v i u) i) ∂μn = ENNReal.ofReal (B.x1_eq u) := by
    intro i u
    let σ : Equiv.Perm (Fin M.n) := Equiv.swap i (bicPlayer0 M)
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin M.n => ℝ) σ) μn μn :=
      measurePreserving_piCongrLeft (fun _ : Fin M.n => μ₁) σ
    have hsymm := hmp.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin M.n => ℝ) σ)
    have hupd_swap : ∀ v : Fin M.n → ℝ,
        B.Q (Function.update v i u) i =
          B.Q (Function.update (v ∘ σ) (bicPlayer0 M) u) (bicPlayer0 M) := by
      intro v
      have h1 := B.hQ_anon σ (Function.update v i u) (bicPlayer0 M)
      have hσ0 : σ (bicPlayer0 M) = i := Equiv.swap_apply_right i (bicPlayer0 M)
      rw [hσ0] at h1; rw [← h1]; congr 1; ext j
      simp only [Function.comp_apply, Function.update]
      by_cases hj : j = bicPlayer0 M
      · subst hj; simp [hσ0]
      · have hσj : σ j ≠ i := by
          intro heq; have := congrArg σ heq
          rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this; exact hj this
        simp [hj, hσj]
    have hmeas0 : Measurable (fun v : Fin M.n → ℝ =>
        ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M))) :=
      ENNReal.measurable_ofReal.comp ((B.hQ_meas (bicPlayer0 M)).comp (hmeas_upd (bicPlayer0 M) u))
    have hcomp_eq : (fun v : Fin M.n → ℝ => ENNReal.ofReal (B.Q (Function.update v i u) i)) =
        fun v => ENNReal.ofReal (B.Q (Function.update ((MeasurableEquiv.piCongrLeft
          (fun _ : Fin M.n => ℝ) σ).symm v) (bicPlayer0 M) u) (bicPlayer0 M)) := by
      ext v
      have hpeq : ((MeasurableEquiv.piCongrLeft (fun _ : Fin M.n => ℝ) σ).symm v) = v ∘ σ := by
        ext j; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      rw [hpeq, hupd_swap v]
    rw [hcomp_eq, hsymm.lintegral_comp hmeas0]
    have hfin : ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M)) ∂μn ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      calc ∫⁻ v, ENNReal.ofReal (B.Q (Function.update v (bicPlayer0 M) u) (bicPlayer0 M)) ∂μn
          ≤ ∫⁻ _v, (1 : ENNReal) ∂μn := lintegral_mono (fun v => ENNReal.ofReal_le_one.mpr
            ((Finset.single_le_sum (fun j _ => B.hQ_nonneg _ j) (Finset.mem_univ _)).trans (B.hQ_sum_le_one _)))
        _ = 1 := by simp
    exact (ENNReal.ofReal_toReal hfin).symm
  have hplayer_int : ∀ i : Fin M.n,
      ∫⁻ v, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ∂μn =
        ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u)) := by
    intro i
    have hmeas_g : Measurable (fun v : Fin M.n → ℝ =>
        if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) :=
      Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply i))
        (ENNReal.measurable_ofReal.comp (B.hQ_meas i)) measurable_const
    dsimp only [μn]; unfold bicProdMeasure
    rw [rr_lintegral_pi_eq_update i hmeas_g]
    have hinner : (fun u : ℝ => ∫⁻ v : Fin M.n → ℝ,
        (if t ≤ (Function.update v i u) i then ENNReal.ofReal (B.Q (Function.update v i u) i) else 0)
        ∂(Measure.pi fun _ : Fin M.n => bicEffMeasure M B.θ)) =
        fun u => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0 := by
      ext u; simp only [Function.update_self]
      by_cases htu : t ≤ u
      · simp only [htu, ↓reduceIte]; exact hanon_int i u
      · simp [htu]
    rw [hinner]
    unfold bicEffMeasure
    rw [lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    have hmeas_ind : Measurable (fun u : ℝ => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) :=
      Measurable.ite measurableSet_Ici (ENNReal.measurable_ofReal.comp B.x1_eq_measurable) measurable_const
    rw [lintegral_dirac' (0 : ℝ) hmeas_ind,
      ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr ht0)),
      mul_zero, zero_add]
    have hdens_meas : Measurable (bicDensity M B.θ) := by
      unfold bicDensity
      refine Measurable.indicator ?_ measurableSet_Icc
      refine ENNReal.measurable_ofReal.comp ((B.θ.hmeas 0).mul ?_)
      exact (M.hf_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
        (fun _ => ⟨le_max_left _ _, max_le M.ha1.le (min_le_left _ _)⟩)).measurable
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hmeas_ind]
    have hcongr' : ∫⁻ u in Icc M.a 1,
        (bicDensity M B.θ * fun u => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) u ∂volume =
        ∫⁻ u in Icc t 1, ENNReal.ofReal (B.x1_eq u * (B.θ.θ 0 u * M.f u)) ∂volume := by
      have h1 : ∀ u ∈ Icc M.a 1,
          (bicDensity M B.θ * fun u => if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) u =
            (Icc t 1).indicator (fun u => ENNReal.ofReal (B.x1_eq u * (B.θ.θ 0 u * M.f u))) u := by
        intro u hu
        have hfext : M.f (max M.a (min 1 u)) = M.f u := by
          simp only [min_eq_right hu.2, max_eq_right hu.1]
        simp only [Pi.mul_apply, bicDensity, Set.indicator_of_mem hu]
        change ENNReal.ofReal (B.θ.θ 0 u * M.f (max M.a (min 1 u))) *
          (if t ≤ u then ENNReal.ofReal (B.x1_eq u) else 0) = _
        rw [hfext]
        by_cases htu : t ≤ u
        · simp only [htu, ↓reduceIte]
          rw [Set.indicator_of_mem (show u ∈ Icc t 1 from ⟨htu, hu.2⟩),
            ← ENNReal.ofReal_mul (mul_nonneg (B.θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2)), mul_comm]
        · simp only [htu, ↓reduceIte, mul_zero]
          rw [Set.indicator_of_notMem (show u ∉ Icc t 1 from fun h => htu h.1)]
      rw [setLIntegral_congr_fun measurableSet_Icc h1,
        lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_eq_self_of_subset_left (Icc_subset_Icc_left ht.1)]
    rw [hcongr']
    have hint_on : IntegrableOn (fun u => B.x1_eq u * (B.θ.θ 0 u * M.f u)) (Icc t 1) volume := by
      have hw := (visit_mul_f_integrableOn M B.θ 0).mono_set (Icc_subset_Icc_left ht.1)
      refine hw.mono' (B.x1_eq_measurable.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hx := B.x1_eq_mem_Icc u
      have hwnn : 0 ≤ B.θ.θ 0 u * M.f u := mul_nonneg (B.θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx.1 hwnn)]
      nlinarith [hx.2]
    have hnn : 0 ≤ᵐ[volume.restrict (Icc t 1)] (fun u => B.x1_eq u * (B.θ.θ 0 u * M.f u)) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact mul_nonneg (B.x1_eq_mem_Icc u).1 (mul_nonneg (B.θ.hnonneg 0 u) (M.f_nonneg_Iic hu.2))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2]
  let E : Set (Fin M.n → ℝ) := {v | ∃ i : Fin M.n, t ≤ v i}
  have hEc : Eᶜ = Set.univ.pi (fun _ : Fin M.n => Iio t) := by ext v; simp [E, Set.mem_pi]
  have hEc_meas : MeasurableSet Eᶜ := by rw [hEc]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Iio)
  have hE_meas : MeasurableSet E := hEc_meas.of_compl
  have hpt : ∀ v : Fin M.n → ℝ,
      ∑ i : Fin M.n, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ≤
        E.indicator (1 : (Fin M.n → ℝ) → ENNReal) v := by
    intro v
    by_cases hv : v ∈ E
    · rw [Set.indicator_of_mem hv, Pi.one_apply]
      have hsum_real : ∑ i : Fin M.n, (if t ≤ v i then B.Q v i else 0) ≤ 1 := by
        calc ∑ i : Fin M.n, (if t ≤ v i then B.Q v i else 0)
            ≤ ∑ i : Fin M.n, B.Q v i := Finset.sum_le_sum (fun i _ => by
              split_ifs; exact le_rfl; exact B.hQ_nonneg v i)
          _ ≤ 1 := B.hQ_sum_le_one v
      have heq_sum : ∑ i : Fin M.n, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) =
          ENNReal.ofReal (∑ i : Fin M.n, if t ≤ v i then B.Q v i else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by split_ifs; exact B.hQ_nonneg v i; exact le_rfl)]
        refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)
      rw [heq_sum]; exact ENNReal.ofReal_le_one.mpr hsum_real
    · rw [Set.indicator_of_notMem hv]
      have h0 : ∀ i : Fin M.n, ¬ (t ≤ v i) := fun i hi => hv ⟨i, hi⟩
      simp [h0]
  have hmeas_term : ∀ i ∈ (Finset.univ : Finset (Fin M.n)),
      Measurable (fun v : Fin M.n → ℝ => if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) :=
    fun i _ => Measurable.ite (measurableSet_Ici.preimage (measurable_pi_apply i))
      (ENNReal.measurable_ofReal.comp (B.hQ_meas i)) measurable_const
  have hlin_sum : ∀ (s : Finset (Fin M.n)) (f : Fin M.n → (Fin M.n → ℝ) → ENNReal),
      (∀ i ∈ s, Measurable (f i)) → ∫⁻ v, ∑ i ∈ s, f i v ∂μn = ∑ i ∈ s, ∫⁻ v, f i v ∂μn := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun v => ∑ i ∈ insert a s, f i v) = fun v => f a v + ∑ i ∈ s, f i v :=
        funext fun v => Finset.sum_insert ha
      rw [hfun, lintegral_add_left hfa, ih hfs]
  have hlin_le : (M.n : ENNReal) * ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u)) ≤
      μn E := by
    calc (M.n : ENNReal) * ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u))
        = ∑ _i : Fin M.n, ENNReal.ofReal (∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin M.n, ∫⁻ v, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ∂μn :=
          Finset.sum_congr rfl (fun i _ => (hplayer_int i).symm)
      _ = ∫⁻ v, ∑ i : Fin M.n, (if t ≤ v i then ENNReal.ofReal (B.Q v i) else 0) ∂μn :=
          (hlin_sum Finset.univ _ hmeas_term).symm
      _ ≤ ∫⁻ v, E.indicator (1 : (Fin M.n → ℝ) → ENNReal) v ∂μn := lintegral_mono hpt
      _ = μn E := lintegral_indicator_one hE_meas
  have hμn_Ec : μn Eᶜ = ENNReal.ofReal ((effDist M B.θ 0 t) ^ M.n) := by
    rw [hEc]; unfold μn bicProdMeasure; rw [Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [bicEffMeasure_apply_Iio_of_pos M B.θ ht0 ht, ENNReal.ofReal_pow (effDist_nonneg B.θ 0 ht.2)]
  have hμn_E : μn E = ENNReal.ofReal (1 - (effDist M B.θ 0 t) ^ M.n) := by
    have hcompl := prob_compl_eq_one_sub (μ := μn) hEc_meas
    rw [compl_compl] at hcompl
    rw [hcompl, hμn_Ec, ← ENNReal.ofReal_one,
      ENNReal.ofReal_sub 1 (pow_nonneg (effDist_nonneg B.θ 0 ht.2) _)]
  rw [hμn_E] at hlin_le
  have hnat_eq : (M.n : ENNReal) = ENNReal.ofReal (M.n : ℝ) := by simp
  rw [hnat_eq, ← ENNReal.ofReal_mul (Nat.cast_nonneg M.n)] at hlin_le
  have hpow_le1 : (effDist M B.θ 0 t) ^ M.n ≤ 1 :=
    pow_le_one₀ (effDist_nonneg B.θ 0 ht.2) (effDist_le_one B.θ 0 ht.2)
  have hreal : (M.n : ℝ) * ∫ u in t..1, B.x1_eq u * (B.θ.θ 0 u * M.f u) ≤
      1 - (effDist M B.θ 0 t) ^ M.n :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hpow_le1)).mp hlin_le
  exact (le_div_iff₀ M.n_pos_real).mpr (by linarith)

end RandomReserveSubgame

/-! ### Part 3: Steps 1–4 and Main Equilibrium Theorem (`thm_random_reserve_eq`) -/

section MainTheorem

/-! #### Elementary Summation-by-Parts Integration Lemmas -/

private lemma sum_by_parts_nonneg :
    ∀ (N : ℕ) (a b : ℕ → ℝ),
      (∀ k < N, a k ≤ a (k + 1)) → (∀ k ≤ N, 0 ≤ b k) → b N = 0 →
      a 0 * b 0 ≤ ∑ k ∈ Finset.range N, a k * (b k - b (k + 1))
  | 0, _, b, _, _, hb0 => by simp [hb0]
  | N + 1, a, b, ha, hb, hbN => by
    rw [Finset.sum_range_succ']
    have ih := sum_by_parts_nonneg N (fun k => a (k + 1)) (fun k => b (k + 1))
      (fun k hk => ha (k + 1) (by omega))
      (fun k hk => hb (k + 1) (by omega))
      hbN
    have ha01 : a 0 ≤ a 1 := ha 0 (by omega)
    have hb1 : 0 ≤ b 1 := hb 1 (by omega)
    nlinarith

private lemma sum_by_parts_upper :
    ∀ (N : ℕ) (a b : ℕ → ℝ),
      (∀ k < N, a k ≤ a (k + 1)) → (∀ k ≤ N, 0 ≤ b k) →
      ∑ k ∈ Finset.range N, a k * (b (k + 1) - b k) ≤ a N * b N - a 0 * b 0
  | 0, _, _, _, _ => by simp
  | N + 1, a, b, ha, hb => by
    rw [Finset.sum_range_succ]
    have ih := sum_by_parts_upper N a b
      (fun k hk => ha k (by omega))
      (fun k hk => hb k (by omega))
    have haN : a N ≤ a (N + 1) := ha N (by omega)
    have hbN : 0 ≤ b (N + 1) := hb (N + 1) le_rfl
    nlinarith

private lemma intervalIntegral_sum_partition {c d : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume c d) {N : ℕ} (hN : 0 < N) (hcd : c ≤ d) :
    let t : ℕ → ℝ := fun k => c + (k : ℝ) / (N : ℝ) * (d - c)
    ∫ u in c..d, f u = ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), f u := by
  intro t
  have hmem : ∀ k ≤ N, t k ∈ Icc c d := by
    intro k hk
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNpos.le
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (Nat.cast_le.mpr hk)
    constructor <;> dsimp only [t] <;> nlinarith
  have hint : ∀ i j : ℕ, i ≤ N → j ≤ N → IntervalIntegrable f volume (t i) (t j) := by
    intro i j hi hj
    exact hf.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc (hmem i hi) (hmem j hj))
  have hpart : ∀ k ≤ N, ∫ u in t 0..t k, f u = ∑ i ∈ Finset.range k, ∫ u in t i..t (i + 1), f u := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ← ih (by omega)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint 0 k (Nat.zero_le N) (by omega))
        (hint k (k + 1) (by omega) hk)).symm
  have h0 : t 0 = c := by simp [t]
  have hN_eq : t N = d := by
    dsimp only [t]
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    rw [div_self hNne, one_mul]; ring
  rw [← h0, ← hN_eq]
  exact hpart N le_rfl

/-- **Abel / Hardy-Littlewood Lemma**: If `ψ` is continuous, nondecreasing, and nonnegative on
`[c, d]`, and `g` is integrable with nonnegative upper-tail integrals `∫_t^d g ≥ 0` for all
`t ∈ [c, d]`, then `∫_c^d ψ(u) g(u) du ≥ 0`. -/
lemma integral_mul_nonneg_of_tail_nonneg {c d : ℝ} (hcd : c ≤ d) {ψ g : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Icc c d)) (hψ_mono : MonotoneOn ψ (Icc c d))
    (hψ_nn : 0 ≤ ψ c) (hg : IntervalIntegrable g volume c d)
    (htail : ∀ t ∈ Icc c d, 0 ≤ ∫ u in t..d, g u) :
    0 ≤ ∫ u in c..d, ψ u * g u := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have habs_int : IntervalIntegrable (fun u => |g u|) volume c d := hg.abs
  have hMg_nn : 0 ≤ ∫ u in c..d, |g u| :=
    intervalIntegral.integral_nonneg hcd (fun _ _ => abs_nonneg _)
  set Mg := ∫ u in c..d, |g u|
  set η := ε / (Mg + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have huc : UniformContinuousOn ψ (Icc c d) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc η hη
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((d - c) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [div_pos (sub_pos.mpr hlt) hδ]
  have hstep_lt : (d - c) / (N : ℝ) < δ := by
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNposR]
    have := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  let t : ℕ → ℝ := fun k => c + (k : ℝ) / (N : ℝ) * (d - c)
  have ht_mem : ∀ k ≤ N, t k ∈ Icc c d := by
    intro k hk
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNposR.le
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNposR).mpr (Nat.cast_le.mpr hk)
    constructor <;> dsimp only [t] <;> nlinarith
  have ht_le : ∀ k < N, t k ≤ t (k + 1) := by
    intro k _
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNposR.le
    dsimp only [t]; nlinarith
  have ht_diff : ∀ k < N, t (k + 1) - t k = (d - c) / (N : ℝ) := by
    intro k _
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    dsimp only [t]; push_cast; field_simp; ring
  have hSN_nn : 0 ≤ ∑ k ∈ Finset.range N, ψ (t k) * (∫ u in t k..t (k + 1), g u) := by
    let b : ℕ → ℝ := fun k => ∫ u in t k..d, g u
    have hrew : ∀ k ∈ Finset.range N,
        ψ (t k) * (∫ u in t k..t (k + 1), g u) = ψ (t k) * (b k - b (k + 1)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 : IntervalIntegrable g volume (t k) (t (k + 1)) :=
        hg.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc (ht_mem k (by omega)) (ht_mem (k + 1) (by omega)))
      have h2 : IntervalIntegrable g volume (t (k + 1)) d :=
        hg.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc (ht_mem (k + 1) (by omega)) (right_mem_Icc.mpr hcd))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp only [b]; congr 1; linarith
    rw [Finset.sum_congr rfl hrew]
    have hlb := sum_by_parts_nonneg N (fun k => ψ (t k)) b
      (fun k hk => hψ_mono (ht_mem k (by omega)) (ht_mem (k + 1) (by omega)) (ht_le k hk))
      (fun k hk => htail (t k) (ht_mem k hk))
      (by dsimp only [b, t]; have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
          rw [div_self hNne, one_mul, add_sub_cancel, intervalIntegral.integral_same])
    have ht0 : t 0 = c := by simp [t]
    have h0 : 0 ≤ ψ (t 0) * b 0 := mul_nonneg (by rw [ht0]; exact hψ_nn) (htail (t 0) (ht_mem 0 (Nat.zero_le N)))
    linarith
  have hψg_int : IntervalIntegrable (fun u => ψ u * g u) volume c d :=
    hg.continuousOn_mul (by rw [uIcc_of_le hcd]; exact hψ_cont)
  have hsplit := intervalIntegral_sum_partition hψg_int hN_pos hcd
  have hsplit_abs := intervalIntegral_sum_partition habs_int hN_pos hcd
  have herr : (∑ k ∈ Finset.range N, ψ (t k) * (∫ u in t k..t (k + 1), g u)) -
      ∫ u in c..d, ψ u * g u ≤ η * Mg := by
    rw [hsplit, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range N, (ψ (t k) * (∫ u in t k..t (k + 1), g u) - ∫ u in t k..t (k + 1), ψ u * g u)
        ≤ ∑ k ∈ Finset.range N, η * (∫ u in t k..t (k + 1), |g u|) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          have htk_le := ht_le k hk
          have hsub_icc : Icc (t k) (t (k + 1)) ⊆ Icc c d :=
            Icc_subset_Icc (ht_mem k (by omega)).1 (ht_mem (k + 1) (by omega)).2
          have hg_k : IntervalIntegrable g volume (t k) (t (k + 1)) :=
            hg.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le htk_le]; exact hsub_icc)
          have hψg_k : IntervalIntegrable (fun u => ψ u * g u) volume (t k) (t (k + 1)) :=
            hψg_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le htk_le]; exact hsub_icc)
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hg_k.const_mul _) hψg_k,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on htk_le ((hg_k.const_mul _).sub hψg_k)
            ((habs_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le htk_le]; exact hsub_icc)).const_mul _) ?_
          intro u hu
          have hdist : dist u (t k) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
            have : u - t k ≤ t (k + 1) - t k := by linarith [hu.2]
            rw [ht_diff k hk] at this
            exact lt_of_le_of_lt this hstep_lt
          have hψd : |ψ (t k) - ψ u| ≤ η := by
            have := hδ_bound u (hsub_icc hu) (t k) (ht_mem k (by omega)) hdist
            rw [Real.dist_eq, abs_sub_comm] at this
            exact this.le
          have h1 : ψ (t k) * g u - ψ u * g u = (ψ (t k) - ψ u) * g u := by ring
          rw [h1]
          calc (ψ (t k) - ψ u) * g u ≤ |(ψ (t k) - ψ u) * g u| := le_abs_self _
            _ = |ψ (t k) - ψ u| * |g u| := abs_mul _ _
            _ ≤ η * |g u| := mul_le_mul_of_nonneg_right hψd (abs_nonneg _)
      _ = η * ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), |g u| := (Finset.mul_sum _ _ _).symm
      _ = η * Mg := by rw [← hsplit_abs]
  have hηMg : η * Mg ≤ ε := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < Mg + 1)]
    nlinarith
  linarith

/-- **Bounded-Variation Integration by Parts Upper Bound (Step 4)**:
If `φ` is continuous, nondecreasing, and nonnegative on `[c, d]`, and `S` is nonnegative on `[c, d]`
with `S x - S c = ∫_c^x dS`, then `∫_c^d φ(u) dS(u) du ≤ φ(d) S(d)`. -/
lemma integral_mono_mul_deriv_le {c d : ℝ} (hcd : c ≤ d) {φ S dS : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc c d)) (hφ_mono : MonotoneOn φ (Icc c d))
    (hφ_nn : 0 ≤ φ c) (hS_nn : ∀ x ∈ Icc c d, 0 ≤ S x)
    (hdS : IntervalIntegrable dS volume c d)
    (hS_eq : ∀ x ∈ Icc c d, S x - S c = ∫ u in c..x, dS u) :
    ∫ u in c..d, φ u * dS u ≤ φ d * S d := by
  rcases eq_or_lt_of_le hcd with rfl | hlt
  · simp [mul_nonneg hφ_nn (hS_nn c ⟨le_rfl, le_rfl⟩)]
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  have habs_int : IntervalIntegrable (fun u => |dS u|) volume c d := hdS.abs
  have hMg_nn : 0 ≤ ∫ u in c..d, |dS u| :=
    intervalIntegral.integral_nonneg hcd (fun _ _ => abs_nonneg _)
  set Mg := ∫ u in c..d, |dS u|
  set η := ε / (Mg + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  have huc : UniformContinuousOn φ (Icc c d) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_bound⟩ := huc η hη
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((d - c) / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [div_pos (sub_pos.mpr hlt) hδ]
  have hstep_lt : (d - c) / (N : ℝ) < δ := by
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hNposR]
    have := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  let t : ℕ → ℝ := fun k => c + (k : ℝ) / (N : ℝ) * (d - c)
  have ht_mem : ∀ k ≤ N, t k ∈ Icc c d := by
    intro k hk
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg k) hNposR.le
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNposR).mpr (Nat.cast_le.mpr hk)
    constructor <;> dsimp only [t] <;> nlinarith
  have ht_le : ∀ k < N, t k ≤ t (k + 1) := by
    intro k _
    have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    have : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNposR.le
    dsimp only [t]; nlinarith
  have ht_diff : ∀ k < N, t (k + 1) - t k = (d - c) / (N : ℝ) := by
    intro k _
    have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
    dsimp only [t]; push_cast; field_simp; ring
  have hSN_le : ∑ k ∈ Finset.range N, φ (t k) * (∫ u in t k..t (k + 1), dS u) ≤ φ d * S d := by
    have hrew : ∀ k ∈ Finset.range N,
        φ (t k) * (∫ u in t k..t (k + 1), dS u) = φ (t k) * (S (t (k + 1)) - S (t k)) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have h1 := hS_eq (t k) (ht_mem k (by omega))
      have h2 := hS_eq (t (k + 1)) (ht_mem (k + 1) (by omega))
      have hi1 : IntervalIntegrable dS volume c (t k) :=
        hdS.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc (left_mem_Icc.mpr hcd) (ht_mem k (by omega)))
      have hi2 : IntervalIntegrable dS volume (t k) (t (k + 1)) :=
        hdS.mono_set (by rw [uIcc_of_le hcd]; exact uIcc_subset_Icc (ht_mem k (by omega)) (ht_mem (k + 1) (by omega)))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      congr 1; linarith
    rw [Finset.sum_congr rfl hrew]
    have hub := sum_by_parts_upper N (fun k => φ (t k)) (fun k => S (t k))
      (fun k hk => hφ_mono (ht_mem k (by omega)) (ht_mem (k + 1) (by omega)) (ht_le k hk))
      (fun k hk => hS_nn (t k) (ht_mem k hk))
    have ht0 : t 0 = c := by simp [t]
    have htN : t N = d := by
      dsimp only [t]; have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
      rw [div_self hNne, one_mul]; ring
    rw [ht0, htN] at hub
    have h0 : 0 ≤ φ c * S c := mul_nonneg hφ_nn (hS_nn c (left_mem_Icc.mpr hcd))
    linarith
  have hφdS_int : IntervalIntegrable (fun u => φ u * dS u) volume c d :=
    hdS.continuousOn_mul (by rw [uIcc_of_le hcd]; exact hφ_cont)
  have hsplit := intervalIntegral_sum_partition hφdS_int hN_pos hcd
  have hsplit_abs := intervalIntegral_sum_partition habs_int hN_pos hcd
  have herr : (∫ u in c..d, φ u * dS u) -
      (∑ k ∈ Finset.range N, φ (t k) * (∫ u in t k..t (k + 1), dS u)) ≤ η * Mg := by
    dsimp only at hsplit hsplit_abs
    rw [hsplit, ← Finset.sum_sub_distrib]
    calc ∑ k ∈ Finset.range N, ((∫ u in t k..t (k + 1), φ u * dS u) - φ (t k) * (∫ u in t k..t (k + 1), dS u))
        ≤ ∑ k ∈ Finset.range N, η * (∫ u in t k..t (k + 1), |dS u|) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          rw [Finset.mem_range] at hk
          have htk_le := ht_le k hk
          have hsub_icc : Icc (t k) (t (k + 1)) ⊆ Icc c d :=
            Icc_subset_Icc (ht_mem k (by omega)).1 (ht_mem (k + 1) (by omega)).2
          have hdS_k : IntervalIntegrable dS volume (t k) (t (k + 1)) :=
            hdS.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le htk_le]; exact hsub_icc)
          have hφdS_k : IntervalIntegrable (fun u => φ u * dS u) volume (t k) (t (k + 1)) :=
            hφdS_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le htk_le]; exact hsub_icc)
          have hcm : φ (t k) * (∫ u in t k..t (k + 1), dS u) = ∫ u in t k..t (k + 1), φ (t k) * dS u :=
            (intervalIntegral.integral_const_mul _ _).symm
          rw [hcm, ← intervalIntegral.integral_sub hφdS_k (hdS_k.const_mul _),
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on htk_le (hφdS_k.sub (hdS_k.const_mul _))
            ((habs_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le htk_le]; exact hsub_icc)).const_mul _) ?_
          intro u hu
          have hdist : dist u (t k) < δ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
            have : u - t k ≤ t (k + 1) - t k := by linarith [hu.2]
            rw [ht_diff k hk] at this
            exact lt_of_le_of_lt this hstep_lt
          have hφd : |φ u - φ (t k)| ≤ η := by
            have := hδ_bound u (hsub_icc hu) (t k) (ht_mem k (by omega)) hdist
            rw [Real.dist_eq] at this; exact this.le
          have h1 : φ u * dS u - φ (t k) * dS u = (φ u - φ (t k)) * dS u := by ring
          rw [h1]
          calc (φ u - φ (t k)) * dS u ≤ |(φ u - φ (t k)) * dS u| := le_abs_self _
            _ = |φ u - φ (t k)| * |dS u| := abs_mul _ _
            _ ≤ η * |dS u| := mul_le_mul_of_nonneg_right hφd (abs_nonneg _)
      _ = η * ∑ k ∈ Finset.range N, ∫ u in t k..t (k + 1), |dS u| := (Finset.mul_sum _ _ _).symm
      _ = η * Mg := by rw [← hsplit_abs]
  have hηMg : η * Mg ≤ ε := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < Mg + 1)]
    nlinarith
  linarith

/-! #### Pointwise `G`, `Γ`, and `Φ(v, q)` Lemmas (Steps 1–3) -/

variable (M : Market)

/-- Winning probability kernel `G(q) = (1 - q)^(n - 1)`. -/
noncomputable def G_n (q : ℝ) : ℝ :=
  (1 - q) ^ (M.n - 1)

/-- Integrated winning probability `Γ(q) = (1 - (1 - q)^n) / n`. -/
noncomputable def Γ_n (q : ℝ) : ℝ :=
  (1 - (1 - q) ^ M.n) / (M.n : ℝ)

/-- Pointwise revenue integrand `Φ(v, q)` from Step 1 of `random-reserve-equilibrium.tex`. -/
noncomputable def Phi (v q : ℝ) : ℝ :=
  HStar M v * (((M.m : ℝ) - 1) * q - (1 - M.F v - v * M.f v)) * G_n M q -
    ((M.m : ℝ) - 1) * (HStar M v + v * hStar M v) * Γ_n M q

lemma Γ_n_zero : Γ_n M 0 = 0 := by
  simp [Γ_n]

lemma Γ_n_hasDerivAt (q : ℝ) : HasDerivAt (Γ_n M) (G_n M q) q := by
  unfold Γ_n G_n
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
    simpa [Pi.sub_def] using (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ M.n)
      ((M.n : ℝ) * (1 - q) ^ (M.n - 1) * (-1)) q := h1.pow M.n
  have h3 : HasDerivAt (fun x : ℝ => (1 - (1 - x) ^ M.n) / (M.n : ℝ))
      ((0 - (M.n : ℝ) * (1 - q) ^ (M.n - 1) * (-1)) / (M.n : ℝ)) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub h2).div_const (M.n : ℝ)
  have hsimp : (0 - (M.n : ℝ) * (1 - q) ^ (M.n - 1) * (-1)) / (M.n : ℝ) = (1 - q) ^ (M.n - 1) := by
    have hn : (M.n : ℝ) ≠ 0 := M.n_pos_real.ne'
    field_simp; ring
  rwa [hsimp] at h3

lemma G_n_hasDerivAt (q : ℝ) :
    HasDerivAt (G_n M) (-(((M.n : ℝ) - 1) * (1 - q) ^ (M.n - 2))) q := by
  unfold G_n
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) q := by
    simpa [Pi.sub_def] using (hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q)
  have h2 := h1.pow (M.n - 1)
  have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega : 1 ≤ M.n), Nat.cast_one]
  have hsub : M.n - 1 - 1 = M.n - 2 := by omega
  rw [hcast, hsub] at h2
  convert h2 using 1; ring

lemma Γ_n_sub_le_linear {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    Γ_n M y - Γ_n M x ≤ G_n M x * (y - x) := by
  have hG_anti : AntitoneOn (G_n M) (Icc 0 1) := by
    intro u hu v hv huv
    unfold G_n
    exact pow_le_pow_left₀ (sub_nonneg.mpr hv.2) (by linarith) (M.n - 1)
  have hftc : Γ_n M y - Γ_n M x = ∫ u in x..y, G_n M u :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => Γ_n_hasDerivAt M u)
      ((continuous_const.sub continuous_id).pow (M.n - 1)).continuousOn.intervalIntegrable).symm
  rw [hftc]
  rcases le_total x y with hxy | hyx
  · calc ∫ u in x..y, G_n M u
        ≤ ∫ _u in x..y, G_n M x :=
          intervalIntegral.integral_mono_on hxy
            (((continuous_const.sub continuous_id).pow (M.n - 1)).continuousOn.intervalIntegrable)
            intervalIntegrable_const (fun u hu => hG_anti hx ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ hu.1)
      _ = G_n M x * (y - x) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  · rw [intervalIntegral.integral_symm]
    have hge : ∫ u in y..x, G_n M x ≤ ∫ u in y..x, G_n M u :=
      intervalIntegral.integral_mono_on hyx intervalIntegrable_const
        (((continuous_const.sub continuous_id).pow (M.n - 1)).continuousOn.intervalIntegrable)
        (fun u hu => hG_anti ⟨hy.1.trans hu.1, hu.2.trans hx.2⟩ hx hu.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    linarith

lemma Γ_n_jensen {T q Qval : ℝ} (hT : T ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hQ : Qval ∈ Icc (0 : ℝ) 1) (hsum : T + ((M.m : ℝ) - 1) * q = (M.m : ℝ) * Qval) :
    Γ_n M T + ((M.m : ℝ) - 1) * Γ_n M q ≤ (M.m : ℝ) * Γ_n M Qval := by
  have h1 := Γ_n_sub_le_linear M hQ hT
  have h2 := Γ_n_sub_le_linear M hQ hq
  have hm1 : 0 ≤ (M.m : ℝ) - 1 := M.m_sub_one_pos_real.le
  have h2' := mul_le_mul_of_nonneg_left h2 hm1
  have hlin : (T - Qval) + ((M.m : ℝ) - 1) * (q - Qval) = 0 := by linarith
  have hmul : G_n M Qval * ((T - Qval) + ((M.m : ℝ) - 1) * (q - Qval)) = 0 := by rw [hlin, mul_zero]
  linarith

/-- **Step 2**: If `ψ_m ≤ 0` on `[a, v*)`, then for every `v ∈ (0, rrVStar M)` and `q ∈ [0, 1]`, `Φ(v, q) ≤ Φ(v, Q(v))`. -/
lemma Phi_le_at_Q_below_rrVStar (hneg : ∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0)
    {v : ℝ} (hv0 : 0 < v) (hv : v < rrVStar M)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    Phi M v q ≤ Phi M v (Q M v) := by
  have hQ_mem : Q M v ∈ Icc (0 : ℝ) 1 :=
    ⟨Q_nonneg M (hv.le.trans (rrVStar_mem_Icc M).2), Q_le_one M (hv.le.trans (rrVStar_mem_Icc M).2)⟩
  set κ := v * HRate M v with hκdef
  have hκ := mul_HRate_le M hv0 (hv.le.trans (rrVStar_mem_Icc M).2)
  have hh_eq : v * hStar M v = HStar M v * κ := by
    simp only [hStar, hv0, hv, and_self, ↓reduceIte, κ]; ring
  have hderiv : ∀ x : ℝ, HasDerivAt (fun u => Phi M v u)
      (((M.m : ℝ) - 1) * HStar M v * (1 - x) ^ (M.n - 2) *
        (((M.n : ℝ) - 1) - κ) * (Q M v - x)) x := by
    intro x
    unfold Phi
    have hd1 : HasDerivAt (fun u => HStar M v * (((M.m : ℝ) - 1) * u - (1 - M.F v - v * M.f v)))
        (HStar M v * ((M.m : ℝ) - 1)) x := by
      have h0 : HasDerivAt (fun u : ℝ => ((M.m : ℝ) - 1) * u - (1 - M.F v - v * M.f v)) ((M.m : ℝ) - 1) x := by
        simpa [Pi.sub_def, mul_one] using ((hasDerivAt_id x).const_mul ((M.m : ℝ) - 1)).sub_const (1 - M.F v - v * M.f v)
      exact h0.const_mul (HStar M v)
    have hd_prod := hd1.mul (G_n_hasDerivAt M x)
    have hd_sub := (Γ_n_hasDerivAt M x).const_mul (((M.m : ℝ) - 1) * (HStar M v + v * hStar M v))
    have hd := hd_prod.sub hd_sub
    convert hd using 1
    -- Algebraic simplification using `κ = ((n-1)/(m-1)) * (Q - v f) / (1 - Q)`
    have hpow : G_n M x = (1 - x) * (1 - x) ^ (M.n - 2) := by
      unfold G_n
      have heq : M.n - 1 = (M.n - 2) + 1 := by have := M.hn; omega
      rw [heq, pow_succ]; ring
    have h1F : 1 - M.F v = (M.m : ℝ) * Q M v := by
      unfold Q; field_simp [M.m_pos_real.ne']
    have hκ_id : ((M.m : ℝ) - 1) * κ * (1 - Q M v) = ((M.n : ℝ) - 1) * (Q M v - v * M.f v) := by
      rw [hκdef, HRate_eq M hneg hv0 hv]; unfold HStarRate
      rw [← A_eq_one_sub_Q]
      have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
      have hA : M.A v ≠ 0 := (M.A_pos (hv.le.trans (rrVStar_mem_Icc M).2)).ne'
      have hv_ne : v ≠ 0 := hv0.ne'
      field_simp
    rw [hh_eq, hpow, h1F]
    linear_combination HStar M v * (1 - x) ^ (M.n - 2) * hκ_id
  -- Sign of derivative: `≥ 0` for `x ≤ Q M v`, `≤ 0` for `Q M v ≤ x`
  have hH_nn : 0 ≤ HStar M v := HStar_nonneg M v
  have hm1_nn : 0 ≤ (M.m : ℝ) - 1 := M.m_sub_one_pos_real.le
  have hκ_nn : 0 ≤ ((M.n : ℝ) - 1) - κ := by linarith [hκ.2]
  have hftc : Phi M v (Q M v) - Phi M v q =
      ∫ x in q..(Q M v), ((M.m : ℝ) - 1) * HStar M v * (1 - x) ^ (M.n - 2) *
        (((M.n : ℝ) - 1) - κ) * (Q M v - x) := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) ?_).symm
    exact (((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow (M.n - 2))).mul
      continuousOn_const).mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable
  rcases le_total q (Q M v) with hle | hge
  · have hnn : 0 ≤ Phi M v (Q M v) - Phi M v q := by
      rw [hftc]
      refine intervalIntegral.integral_nonneg hle (fun x hx => ?_)
      have h1x : 0 ≤ (1 - x) ^ (M.n - 2) := pow_nonneg (sub_nonneg.mpr (hx.2.trans hQ_mem.2)) _
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm1_nn hH_nn) h1x) hκ_nn) (sub_nonneg.mpr hx.2)
    linarith
  · have hnn : 0 ≤ Phi M v (Q M v) - Phi M v q := by
      rw [hftc, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hge (fun x hx => ?_)
      have h1x : 0 ≤ (1 - x) ^ (M.n - 2) := pow_nonneg (sub_nonneg.mpr (hx.2.trans hq.2)) _
      have hle0 : ((M.m : ℝ) - 1) * HStar M v * (1 - x) ^ (M.n - 2) *
          (((M.n : ℝ) - 1) - κ) * (Q M v - x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg (mul_nonneg hm1_nn hH_nn) h1x) hκ_nn) (sub_nonpos.mpr hx.1)
      linarith
    linarith

/-- **Step 3 pointwise bound**: For `v ∈ [rrVStar M, 1]` and `q ∈ [0, 1]`,
`Φ(v, q) - ψ_m(v) f(v) G(q) ≤ Φ(v, Q(v)) - ψ_m(v) f(v) G(Q(v))`. -/
lemma Phi_sub_psi_le_at_Q_above_rrVStar {v : ℝ} (hv : v ∈ Icc (rrVStar M) 1)
    {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    Phi M v q - M.psi v * M.f v * G_n M q ≤ Phi M v (Q M v) - M.psi v * M.f v * G_n M (Q M v) := by
  have hQ_mem : Q M v ∈ Icc (0 : ℝ) 1 := ⟨Q_nonneg M hv.2, Q_le_one M hv.2⟩
  have hH1 : HStar M v = 1 := HStar_of_rrVStar_le M hv.1
  have hh0 : hStar M v = 0 := by simp [hStar, not_lt.mpr hv.1]
  have hpsi_f : M.psi v * M.f v = v * M.f v - Q M v := by
    have hv_icc : v ∈ Icc M.a 1 := ⟨(rrVStar_mem_Icc M).1.trans hv.1, hv.2⟩
    have := Q_sub_vf_eq_neg_f_psi M hv_icc
    linarith
  have h1F : 1 - M.F v = (M.m : ℝ) * Q M v := by
    unfold Q; field_simp [M.m_pos_real.ne']
  have hsimp : ∀ x : ℝ, Phi M v x - M.psi v * M.f v * G_n M x =
      ((M.m : ℝ) - 1) * ((x - Q M v) * G_n M x - Γ_n M x) := by
    intro x
    unfold Phi
    rw [hH1, hh0, mul_zero, add_zero, one_mul, hpsi_f, h1F]
    ring
  rw [hsimp q, hsimp (Q M v), sub_self, zero_mul, zero_sub]
  refine mul_le_mul_of_nonneg_left ?_ M.m_sub_one_pos_real.le
  -- Show `(q - Q M v) * G_n M q - Γ_n M q ≤ - Γ_n M (Q M v)`, i.e. `Γ_n M (Q M v) - Γ_n M q ≤ G_n M q * (Q M v - q)`
  have := Γ_n_sub_le_linear M hq hQ_mem
  linarith

/-- **Step 1 (Unified Integration by Parts)**: For any `θ : VisitStrategy M`, with
`q(v) = 1 - FrivOf M (effDist M θ 0) v`, `y(v) = H*(v) G(q(v))`, and `s_riv(v) = ∫_0^v y`,
we have `∫_0^1 (v y(v) - s_riv(v)) θ_0(v) f(v) dv = ∫_0^1 Φ(v, q(v)) dv`. -/
lemma rr_step1_ibp (θ : VisitStrategy M) :
    let F1 := effDist M θ 0
    let q : ℝ → ℝ := fun v => 1 - FrivOf M F1 v
    let y : ℝ → ℝ := fun v => HStar M v * G_n M (q v)
    let sriv : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, y u
    ∫ v in (0 : ℝ)..1, (v * y v - sriv v) * θ.θ 0 v * M.f v = ∫ v in (0 : ℝ)..1, Phi M v (q v) := by
  intro F1 q y sriv
  let T : ℝ → ℝ := fun v => 1 - F1 v
  let dq : ℝ → ℝ := fun v => (θ.θ 0 v - 1) * M.f v / ((M.m : ℝ) - 1)
  have hm1_ne : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
  have hT_cont : ContinuousOn T (Icc 0 1) :=
    continuousOn_const.sub ((effDist_continuousOn θ 0).mono Icc_subset_Iic_self)
  have hq_eq_T : ∀ v : ℝ, q v = (1 - M.F v - T v) / ((M.m : ℝ) - 1) := by
    intro v; dsimp only [q, T, FrivOf]; field_simp [hm1_ne]; ring
  have hq_cont : ContinuousOn q (Icc 0 1) := by
    have heq : EqOn q (fun v => (1 - M.F v - T v) / ((M.m : ℝ) - 1)) (Icc 0 1) :=
      fun v _ => hq_eq_T v
    exact (((continuousOn_const.sub (M.F_continuousOn_Iic.mono Icc_subset_Iic_self)).sub hT_cont).div_const _).congr heq
  have hT_sub : ∀ v ∈ Icc (0 : ℝ) 1, T v - T 0 = ∫ u in (0 : ℝ)..v, -(θ.θ 0 u * M.f u) := by
    intro v hv
    dsimp only [T, F1]
    rw [intervalIntegral.integral_neg, ← effDist_sub θ 0 zero_le_one hv.2]
    ring
  have hq_sub : ∀ v ∈ Icc (0 : ℝ) 1, q v - q 0 = ∫ u in (0 : ℝ)..v, dq u := by
    intro v hv
    rw [hq_eq_T v, hq_eq_T 0]
    have hF := M.integral_f zero_le_one hv.2
    have hT := hT_sub v hv
    have hi1 := θ.mul_f_intervalIntegrable 0 zero_le_one hv.2
    have hi2 := M.f_intervalIntegrable zero_le_one hv.2
    have hcongr : ∫ u in (0 : ℝ)..v, dq u = ((∫ u in (0 : ℝ)..v, θ.θ 0 u * M.f u) - ∫ u in (0 : ℝ)..v, M.f u) / ((M.m : ℝ) - 1) := by
      rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr (fun u _ => by dsimp only [dq]; ring)
    rw [hcongr, hF, ← effDist_sub θ 0 zero_le_one hv.2]
    dsimp only [T, F1]; field_simp [hm1_ne]; ring
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    (HStar_continuous M).continuousOn.mul ((continuousOn_const.sub hq_cont).pow (M.n - 1))
  have hsriv_cont : ContinuousOn sriv (Icc 0 1) := by
    have hion : IntegrableOn y (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hy_cont.intervalIntegrable_of_Icc zero_le_one)
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hion
  have hsriv_0 : sriv 0 = 0 := by simp [sriv]
  have hT_1 : T 1 = 0 := by simp [T, F1, vs_effDist_one]
  have hq_1 : q 1 = 0 := by rw [hq_eq_T 1, M.hF_1, hT_1]; simp
  -- IBP 1: `∫_0^1 (-sriv) * θ_0 * f = - ∫_0^1 T * y`
  have hibp1 := vs_indef_integral_mul_sub zero_le_one
    (θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).neg
    (hy_cont.intervalIntegrable_of_Icc zero_le_one)
    hT_cont hsriv_cont hT_sub (fun v _ => by rw [hsriv_0, sub_zero])
  rw [hT_1, hsriv_0, zero_mul, mul_zero, sub_self] at hibp1
  have hi_sriv : IntervalIntegrable (fun v => -(θ.θ 0 v * M.f v) * sriv v) volume 0 1 :=
    (θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).neg.mul_continuousOn
      (by rw [uIcc_of_le zero_le_one]; exact hsriv_cont)
  have hi_Ty : IntervalIntegrable (fun v => T v * y v) volume 0 1 :=
    (hT_cont.mul hy_cont).intervalIntegrable_of_Icc zero_le_one
  dsimp only [Pi.neg_apply] at hibp1
  rw [intervalIntegral.integral_add hi_sriv hi_Ty] at hibp1
  -- IBP 2: `∫_0^1 (v * H*(v)) * (G(q(v)) * dq(v)) = - ∫_0^1 (H*(v) + v * h*(v)) * Γ(q(v))`
  have hΓq_cont : ContinuousOn (fun v => Γ_n M (q v)) (Icc 0 1) :=
    ((continuousOn_const.sub ((continuousOn_const.sub hq_cont).pow M.n)).div_const _)
  have hdq_int : IntervalIntegrable dq volume 0 1 :=
    (((θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).sub
      (M.f_intervalIntegrable zero_le_one le_rfl)).div_const ((M.m : ℝ) - 1)).congr (fun v _ => by dsimp only [dq]; ring)
  have hG_dq_int : IntervalIntegrable (fun v => G_n M (q v) * dq v) volume 0 1 :=
    hdq_int.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact (continuousOn_const.sub hq_cont).pow (M.n - 1))
  -- Prove `Γ(q(v)) - Γ(q(0)) = ∫_0^v G(q(u)) * dq(u)` by approximating or directly via chain rule on polynomials!
  -- Notice `Γ(q(v)) = (1 - (1 - q(v))^n) / n`, and `1 - q(v)` is an indefinite integral of `-dq(v)`!
  -- By induction on `k`, `(1 - q(v))^k - (1 - q(0))^k = ∫_0^v k * (1 - q(u))^(k-1) * (-dq(u))` using `vs_indef_integral_mul_sub`!
  have hpow_sub : ∀ (k : ℕ) (v : ℝ), v ∈ Icc (0 : ℝ) 1 →
      (1 - q v) ^ k - (1 - q 0) ^ k = ∫ u in (0 : ℝ)..v, (k : ℝ) * (1 - q u) ^ (k - 1) * (-dq u) := by
    intro k
    induction k with
    | zero => intro v _; simp
    | succ k ih =>
      intro v hv
      have h1q_cont : ContinuousOn (fun u => 1 - q u) (Icc 0 v) :=
        (continuousOn_const.sub hq_cont).mono (Icc_subset_Icc_right hv.2)
      have h1q_pow_cont : ContinuousOn (fun u => (1 - q u) ^ k) (Icc 0 v) := h1q_cont.pow k
      have hdq_v : IntervalIntegrable (fun u => -dq u) volume 0 v :=
        (hdq_int.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hv)).neg
      have hih_int : IntervalIntegrable (fun u => (k : ℝ) * (1 - q u) ^ (k - 1) * (-dq u)) volume 0 v := by
        have hc : ContinuousOn (fun u => (k : ℝ) * (1 - q u) ^ (k - 1)) (Icc 0 v) :=
          continuousOn_const.mul (h1q_cont.pow (k - 1))
        exact hdq_v.continuousOn_mul (by rw [uIcc_of_le hv.1]; exact hc)
      have h1q_eq : ∀ x ∈ Icc (0 : ℝ) v, (1 - q x) - (1 - q 0) = ∫ u in (0 : ℝ)..x, (-dq u) := by
        intro x hx
        rw [intervalIntegral.integral_neg, ← hq_sub x ⟨hx.1, hx.2.trans hv.2⟩]; ring
      have hprod := vs_indef_integral_mul_sub hv.1 hdq_v hih_int h1q_cont h1q_pow_cont h1q_eq
        (fun x hx => ih x ⟨hx.1, hx.2.trans hv.2⟩)
      have hlhs : (1 - q v) ^ (k + 1) - (1 - q 0) ^ (k + 1) =
          (1 - q v) * (1 - q v) ^ k - (1 - q 0) * (1 - q 0) ^ k := by simp [pow_succ']
      rw [hlhs, hprod]
      apply intervalIntegral.integral_congr
      intro u _
      cases k with
      | zero => simp
      | succ k' =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ']
        ring
  have hΓq_eq : ∀ v ∈ Icc (0 : ℝ) 1, Γ_n M (q v) - Γ_n M (q 0) = ∫ u in (0 : ℝ)..v, G_n M (q u) * dq u := by
    intro v hv
    have hp := hpow_sub M.n v hv
    unfold Γ_n G_n
    have hn : (M.n : ℝ) ≠ 0 := M.n_pos_real.ne'
    have hcongr : ∫ u in (0 : ℝ)..v, (1 - q u) ^ (M.n - 1) * dq u =
        -(∫ u in (0 : ℝ)..v, (M.n : ℝ) * (1 - q u) ^ (M.n - 1) * (-dq u)) / (M.n : ℝ) := by
      rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
      exact intervalIntegral.integral_congr (fun u _ => by field_simp [hn])
    rw [hcongr, ← hp]
    field_simp [hn]; ring
  have hvH_cont : ContinuousOn (fun v => v * HStar M v) (Icc 0 1) :=
    (continuous_id.mul (HStar_continuous M)).continuousOn
  have hvH_deriv_int : IntervalIntegrable (fun v => HStar M v + v * hStar M v) volume 0 1 :=
    ((HStar_continuous M).continuousOn.intervalIntegrable).add
      (mul_hStar_intervalIntegrable M ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
  have hibp2 := vs_indef_integral_mul_sub zero_le_one hvH_deriv_int hG_dq_int hvH_cont hΓq_cont
    (fun v hv => by rw [zero_mul, sub_zero]; exact mul_HStar_sub M hv) hΓq_eq
  rw [hq_1, Γ_n_zero, mul_zero, zero_mul, zero_mul, sub_self] at hibp2
  have hi_HΓ : IntervalIntegrable (fun v => (HStar M v + v * hStar M v) * Γ_n M (q v)) volume 0 1 :=
    hvH_deriv_int.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hΓq_cont)
  have hi_vHGdq : IntervalIntegrable (fun v => v * HStar M v * (G_n M (q v) * dq v)) volume 0 1 :=
    hG_dq_int.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact hvH_cont)
  rw [intervalIntegral.integral_add hi_HΓ hi_vHGdq] at hibp2
  -- Combine IBP 1 and IBP 2!
  have hi_vyθf : IntervalIntegrable (fun v => v * y v * (θ.θ 0 v * M.f v)) volume 0 1 :=
    (θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).continuousOn_mul
      (by rw [uIcc_of_le zero_le_one]; exact continuousOn_id.mul hy_cont)
  have hi_vyf : IntervalIntegrable (fun v => v * y v * M.f v) volume 0 1 :=
    (M.f_intervalIntegrable zero_le_one le_rfl).continuousOn_mul
      (by rw [uIcc_of_le zero_le_one]; exact continuousOn_id.mul hy_cont)
  have hθf_eq : ∀ v : ℝ, v * y v * (θ.θ 0 v * M.f v) =
      v * y v * M.f v + ((M.m : ℝ) - 1) * (v * HStar M v * (G_n M (q v) * dq v)) := by
    intro v; dsimp only [y, dq]; field_simp [hm1_ne]; ring
  have hvy_int : ∫ v in (0 : ℝ)..1, v * y v * (θ.θ 0 v * M.f v) =
      (∫ v in (0 : ℝ)..1, v * y v * M.f v) -
        ((M.m : ℝ) - 1) * ∫ v in (0 : ℝ)..1, (HStar M v + v * hStar M v) * Γ_n M (q v) := by
    rw [intervalIntegral.integral_congr (fun v _ => hθf_eq v),
      intervalIntegral.integral_add hi_vyf (hi_vHGdq.const_mul _),
      intervalIntegral.integral_const_mul]
    have hneg : ∫ v in (0 : ℝ)..1, v * HStar M v * (G_n M (q v) * dq v) =
        -∫ v in (0 : ℝ)..1, (HStar M v + v * hStar M v) * Γ_n M (q v) := by linarith
    rw [hneg]; ring
  have hLHS_split : ∫ v in (0 : ℝ)..1, (v * y v - sriv v) * θ.θ 0 v * M.f v =
      (∫ v in (0 : ℝ)..1, v * y v * (θ.θ 0 v * M.f v)) +
        ∫ v in (0 : ℝ)..1, -(θ.θ 0 v * M.f v) * sriv v := by
    rw [← intervalIntegral.integral_add hi_vyθf hi_sriv]
    exact intervalIntegral.integral_congr (fun v _ => by ring)
  rw [hLHS_split, hvy_int]
  have hsriv_eq : ∫ v in (0 : ℝ)..1, -(θ.θ 0 v * M.f v) * sriv v = -∫ v in (0 : ℝ)..1, T v * y v := by linarith
  rw [hsriv_eq]
  have hRHS_eq : ∫ v in (0 : ℝ)..1, Phi M v (q v) =
      (∫ v in (0 : ℝ)..1, v * y v * M.f v) -
        ((M.m : ℝ) - 1) * (∫ v in (0 : ℝ)..1, (HStar M v + v * hStar M v) * Γ_n M (q v)) -
        ∫ v in (0 : ℝ)..1, T v * y v := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_vyf (hi_HΓ.const_mul _),
      ← intervalIntegral.integral_sub (hi_vyf.sub (hi_HΓ.const_mul _)) hi_Ty]
    refine intervalIntegral.integral_congr (fun v _ => ?_)
    unfold Phi; dsimp only [y]
    have hT_q : T v = 1 - M.F v - ((M.m : ℝ) - 1) * q v := by
      rw [hq_eq_T v]; field_simp [hm1_ne]; ring
    rw [hT_q]; ring
  linarith

/-- On-path revenue under `SPA(H*)` equals `n * ∫_0^1 Φ(v, Q(v)) dv`. -/
lemma rrSellerRev_onPath_eq_Phi (θ : VisitStrategy M)
    (hF : ∀ v ∈ Icc (0 : ℝ) 1, effDist M θ 0 v = M.A v) :
    rrSellerRev M (HStar M) θ 0 / (M.n : ℝ) = ∫ v in (0 : ℝ)..1, Phi M v (Q M v) := by
  have hFriv_A : ∀ v ∈ Icc (0 : ℝ) 1, FrivOf M (effDist M θ 0) v = M.A v := by
    intro v hv
    unfold FrivOf Market.A
    rw [hF v hv]
    unfold Market.A
    have hm : (M.m : ℝ) ≠ 0 := M.m_pos_real.ne'
    have hm1 : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
    field_simp; ring
  have hq_Q : ∀ v ∈ Icc (0 : ℝ) 1, 1 - FrivOf M (effDist M θ 0) v = Q M v := by
    intro v hv; rw [hFriv_A v hv, Q_eq_one_sub_A]
  have hibp := rr_step1_ibp M θ
  have hLHS : rrSellerRev M (HStar M) θ 0 / (M.n : ℝ) =
      ∫ v in (0 : ℝ)..1, (v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
        ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) * θ.θ 0 v * M.f v := by
    unfold rrSellerRev
    rw [mul_div_cancel_left₀ _ M.n_pos_real.ne']
    have hbelow : ∫ v in (0 : ℝ)..M.a, (v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
        ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) * θ.θ 0 v * M.f v = 0 := by
      have hcongr : ∫ v in (0 : ℝ)..M.a, (v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
          ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) * θ.θ 0 v * M.f v =
          ∫ _ in (0 : ℝ)..M.a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with v hv hmem
        rw [uIoc_of_le M.ha0] at hmem
        rw [M.hf_below v (lt_of_le_of_ne hmem.2 hv), mul_zero]
      rw [hcongr]; simp
    have h1 : IntervalIntegrable (fun v => (v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
        ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) * θ.θ 0 v * M.f v) volume 0 M.a := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      change ∀ᵐ v ∂(volume.restrict (uIoc 0 M.a)), (0 : ℝ) = _
      rw [ae_restrict_iff' measurableSet_uIoc]
      have hne : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with v hv hmem
      rw [uIoc_of_le M.ha0] at hmem
      rw [M.hf_below v (lt_of_le_of_ne hmem.2 hv), mul_zero]
    have h2 : IntervalIntegrable (fun v => (v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
        ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) * θ.θ 0 v * M.f v) volume M.a 1 := by
      have hy_cont : ContinuousOn (fun v => HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) (Icc 0 1) :=
        ((HStar_continuous M).continuousOn.mul ((M.A_continuousOn_Iic.mono Icc_subset_Iic_self).pow (M.n - 1))).congr
          (fun v hv => by unfold G_n; simp only [Pi.mul_apply, Pi.pow_apply, sub_sub_cancel, hFriv_A v hv])
      have hs_cont : ContinuousOn (fun v => ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) (Icc 0 1) := by
        have hion : IntegrableOn (fun v => HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) (uIcc (0 : ℝ) 1) volume := by
          rw [uIcc_of_le zero_le_one]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hy_cont.intervalIntegrable_of_Icc zero_le_one)
        simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hion
      have hcoef : ContinuousOn (fun v => v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
          ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) (Icc M.a 1) :=
        ((continuousOn_id.mul hy_cont).sub hs_cont).mono (Icc_subset_Icc_left M.ha0)
      have h2' : IntervalIntegrable (fun v => (v * (HStar M v * G_n M (1 - FrivOf M (effDist M θ 0) v)) -
          ∫ u in (0 : ℝ)..v, HStar M u * G_n M (1 - FrivOf M (effDist M θ 0) u)) * (θ.θ 0 v * M.f v)) volume M.a 1 :=
        (θ.mul_f_intervalIntegrable 0 M.ha1.le le_rfl).continuousOn_mul
          (by rw [uIcc_of_le M.ha1.le]; exact hcoef)
      exact h2'.congr (fun v _ => by ring)
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hbelow, zero_add]
    refine intervalIntegral.integral_congr (fun v hv => ?_)
    rw [uIcc_of_le M.ha1.le] at hv
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hv.1, hv.2⟩
    unfold rrPayment rrSurplus rrAlloc G_n
    rw [sub_sub_cancel, hFriv_A v hv01, hF v hv01]
    have hsurp : ∫ u in (0 : ℝ)..v, HStar M u * (effDist M θ 0 u) ^ (M.n - 1) =
        ∫ u in (0 : ℝ)..v, HStar M u * (1 - (1 - FrivOf M (effDist M θ 0) u)) ^ (M.n - 1) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hv01.1] at hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.trans hv.2⟩
      rw [sub_sub_cancel, hF u hu01, hFriv_A u hu01]
    rw [hsurp]
  rw [hLHS, hibp]
  exact intervalIntegral.integral_congr (fun v hv => by rw [uIcc_of_le zero_le_one] at hv; dsimp only; rw [hq_Q v hv])

/-! #### Positive Part `σ⁺` and Step 4 -/

/-- Any set `E ⊆ ℝ` has at most countably many isolated points. -/
private lemma rr_countable_isolated_points (E : Set ℝ) :
    {v ∈ E | ∃ δ > 0, Metric.ball v δ ∩ E = {v}}.Countable := by
  let Iso := {v ∈ E | ∃ δ > 0, Metric.ball v δ ∩ E = {v}}
  have hex_rat : ∀ v : Iso, ∃ p : ℚ × ℚ, (p.1 : ℝ) < v.1 ∧ (v.1 : ℝ) < p.2 ∧
      Ioo (p.1 : ℝ) (p.2 : ℝ) ∩ E = {v.1} := by
    rintro ⟨v, hvE, δ, hδ, hball⟩
    obtain ⟨q1, hq1_gt, hq1_lt⟩ := exists_rat_btwn (show v - δ < v by linarith)
    obtain ⟨q2, hq2_gt, hq2_lt⟩ := exists_rat_btwn (show v < v + δ by linarith)
    refine ⟨(q1, q2), hq1_lt, hq2_gt, ?_⟩
    ext u; simp only [mem_inter_iff, mem_Ioo, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, huE⟩
      have hu_ball : u ∈ Metric.ball v δ ∩ E := by
        refine ⟨?_, huE⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      rw [hball, mem_singleton_iff] at hu_ball; exact hu_ball
    · rintro rfl; exact ⟨⟨hq1_lt, hq2_gt⟩, hvE⟩
  choose f hf using hex_rat
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 := (hf x).2.2; have h2 := (hf y).2.2; rw [hxy] at h1
    exact Subtype.ext (Set.singleton_eq_singleton_iff.mp (h1.symm.trans h2))
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- For any `f : ℝ → ℝ` with right derivative `d` at `v`, `max f 0` has right derivative
`if 0 < f v then d else if f v = 0 then max d 0 else 0` at `v`. -/
private lemma hasDerivWithinAt_max_zero {f : ℝ → ℝ} {d v : ℝ}
    (hf : HasDerivWithinAt f d (Ioi v) v) :
    HasDerivWithinAt (fun u => max (f u) 0)
      (if 0 < f v then d else if f v = 0 then max d 0 else 0) (Ioi v) v := by
  have hcont : ContinuousWithinAt f (Ioi v) v := hf.continuousWithinAt
  rcases lt_trichotomy (f v) 0 with hlt | heq | hgt
  · simp only [not_lt.mpr hlt.le, ↓reduceIte, hlt.ne]
    refine (hasDerivWithinAt_const v (Ioi v) (0 : ℝ)).congr_of_eventuallyEq ?_ (max_eq_right hlt.le)
    filter_upwards [hcont.eventually (Iio_mem_nhds hlt)] with u hu
    exact max_eq_right (le_of_lt hu)
  · simp only [heq, lt_irrefl, ↓reduceIte]
    rw [hasDerivWithinAt_iff_tendsto_slope] at hf ⊢
    rw [Metric.tendsto_nhdsWithin_nhds] at hf ⊢
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := hf ε hε
    refine ⟨δ, hδ, fun u hu hdist => ?_⟩
    have huv : 0 < u - v := sub_pos.mpr hu.1
    have h1 := hball hu hdist
    rw [slope_def_field, heq, max_eq_right le_rfl, sub_zero, Real.dist_eq]
    rw [slope_def_field, heq, sub_zero, Real.dist_eq] at h1
    have hmax_div : max (f u) 0 / (u - v) = max (f u / (u - v)) 0 := by
      rcases le_total (f u) 0 with hfu | hfu
      · rw [max_eq_right hfu, zero_div, max_eq_right (div_nonpos_of_nonpos_of_nonneg hfu huv.le)]
      · rw [max_eq_left hfu, max_eq_left (div_nonneg hfu huv.le)]
    rw [hmax_div]
    have habs : |max (f u / (u - v)) 0 - max d 0| ≤ |f u / (u - v) - d| := by
      rcases le_total (f u / (u - v)) 0 with h1' | h1' <;> rcases le_total d 0 with h2' | h2'
      · rw [max_eq_right h1', max_eq_right h2', sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right h1', max_eq_left h2', zero_sub, abs_neg, abs_of_nonneg h2',
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left h1', max_eq_right h2', sub_zero, abs_of_nonneg h1',
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left h1', max_eq_left h2']
    exact lt_of_le_of_lt habs h1
  · simp only [hgt, ↓reduceIte]
    refine hf.congr_of_eventuallyEq ?_ (max_eq_left hgt.le)
    filter_upwards [hcont.eventually (Ioi_mem_nhds hgt)] with u hu
    exact max_eq_left (le_of_lt hu)

/-- Monotonicity of `v ↦ v f(v) + F(v)` on `[M.a, rrVStar M]` when `M.a < rrVStar M` and `ψ_m` is
nondecreasing on `[M.a, 1]` (Step 4). -/
lemma mul_f_add_F_monotoneOn (hpsi : MonotoneOn M.psi (Icc M.a 1)) (hlt : M.a < rrVStar M) :
    MonotoneOn (fun v => v * M.f v + M.F v) (Icc M.a (rrVStar M)) := by
  intro u hu v hv huv
  have hu_icc : u ∈ Icc M.a 1 := ⟨hu.1, hu.2.trans (rrVStar_mem_Icc M).2⟩
  have hv_icc : v ∈ Icc M.a 1 := ⟨hv.1, hv.2.trans (rrVStar_mem_Icc M).2⟩
  have hpsi_u : M.psi u ≤ 0 := by
    rcases eq_or_lt_of_le hu.2 with rfl | h
    · rw [psi_rrVStar_eq_zero_of_a_lt_rrVStar M hlt]
    · exact (psi_neg_of_lt_rrVStar M hpsi ⟨hu.1, h⟩).le
  have hpsi_v : M.psi v ≤ 0 := by
    rcases eq_or_lt_of_le hv.2 with rfl | h
    · rw [psi_rrVStar_eq_zero_of_a_lt_rrVStar M hlt]
    · exact (psi_neg_of_lt_rrVStar M hpsi ⟨hv.1, h⟩).le
  have hpsi_uv : M.psi u ≤ M.psi v := hpsi hu_icc hv_icc huv
  let g : ℝ → ℝ := fun x => x / (x - M.psi x)
  have hden_pos : ∀ x ∈ Icc M.a (rrVStar M), 0 < x - M.psi x := by
    intro x hx
    have hx_icc : x ∈ Icc M.a 1 := ⟨hx.1, hx.2.trans (rrVStar_mem_Icc M).2⟩
    have hdiff : x - M.psi x = Q M x / M.f x := by
      unfold Q Market.psi; field_simp [M.m_pos_real.ne', (M.hf_pos x hx_icc).ne']; ring
    rw [hdiff]
    have hFx_lt1 : M.F x < 1 := by
      rw [← M.hF_1]
      exact M.F_strictMonoOn hx_icc (right_mem_Icc.mpr M.ha1.le) (lt_of_le_of_lt hx.2 (rrVStar_lt_one M))
    exact div_pos (div_pos (sub_pos.mpr hFx_lt1) M.m_pos_real) (M.hf_pos x hx_icc)
  have hxf_eq : ∀ x ∈ Icc M.a (rrVStar M), x * M.f x = Q M x * g x := by
    intro x hx
    have hx_icc : x ∈ Icc M.a 1 := ⟨hx.1, hx.2.trans (rrVStar_mem_Icc M).2⟩
    have hdiff : x - M.psi x = Q M x / M.f x := by
      unfold Q Market.psi; field_simp [M.m_pos_real.ne', (M.hf_pos x hx_icc).ne']; ring
    dsimp only [g]; rw [hdiff]
    have hQpos : Q M x ≠ 0 := by
      have hFx_lt1 : M.F x < 1 := by
        rw [← M.hF_1]
        exact M.F_strictMonoOn hx_icc (right_mem_Icc.mpr M.ha1.le) (lt_of_le_of_lt hx.2 (rrVStar_lt_one M))
      exact (div_pos (sub_pos.mpr hFx_lt1) M.m_pos_real).ne'
    have hfne : M.f x ≠ 0 := (M.hf_pos x hx_icc).ne'
    field_simp
  have hg_mono : g u ≤ g v := by
    dsimp only [g]
    rw [div_le_div_iff₀ (hden_pos u hu) (hden_pos v hv)]
    have hu0 : 0 ≤ u := M.ha0.trans hu.1
    nlinarith
  have hgu_le1 : g u ≤ 1 := by
    dsimp only [g]
    rw [div_le_one (hden_pos u hu)]
    linarith
  dsimp only
  rw [hxf_eq u hu, hxf_eq v hv]
  have hQ_diff : Q M v - Q M u = -(M.F v - M.F u) / (M.m : ℝ) := by unfold Q; ring
  have hF_diff : 0 ≤ M.F v - M.F u := sub_nonneg.mpr (M.F_strictMonoOn.monotoneOn hu_icc hv_icc huv)
  have hQv_nn : 0 ≤ Q M v := Q_nonneg M hv_icc.2
  have hm_ge2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
  have hcoef : 0 ≤ 1 - g u / (M.m : ℝ) := by
    have : g u / (M.m : ℝ) ≤ 1 := by rw [div_le_one M.m_pos_real]; linarith
    linarith
  have halg : (Q M v * g v + M.F v) - (Q M u * g u + M.F u) =
      Q M v * (g v - g u) + (1 - g u / (M.m : ℝ)) * (M.F v - M.F u) := by
    have : g u * (Q M v - Q M u) = -(g u / (M.m : ℝ)) * (M.F v - M.F u) := by
      rw [hQ_diff]; ring
    linarith
  have hnn : 0 ≤ Q M v * (g v - g u) + (1 - g u / (M.m : ℝ)) * (M.F v - M.F u) :=
    add_nonneg (mul_nonneg hQv_nn (sub_nonneg.mpr hg_mono)) (mul_nonneg hcoef hF_diff)
  linarith

/-- **Main Equilibrium Theorem.** Suppose that `ψ_m` is nondecreasing on `[v*, 1]` (P1), at most
zero on `[a, v*)` (P2), and that `v f(v) + F(v)` is nondecreasing on `[a, v*]` (P3). Then every
arbitrary `AnonymousBICMech M` deviation by seller `0` under every sequentially rational
continuation `IsSR_BIC_RR M (HStar M) B` earns at most the on-path revenue. -/
theorem thm_random_reserve_eq_weak (hP1 : MonotoneOn M.psi (Icc (rrVStar M) 1))
    (hP2 : ∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0)
    (hP3 : MonotoneOn (fun v => v * M.f v + M.F v) (Icc M.a (rrVStar M)))
    (B : AnonymousBICMech M) (hSR : IsSR_BIC_RR M (HStar M) B) :
    B.sellerRev ≤ rrSellerRev M (HStar M) (uniformVisit M) 0 := by
  -- Setup notation
  let F1 := effDist M B.θ 0
  let Friv := FrivOf M F1
  let T : ℝ → ℝ := fun v => 1 - F1 v
  let q : ℝ → ℝ := fun v => 1 - Friv v
  let y : ℝ → ℝ := fun v => HStar M v * G_n M (q v)
  let sriv : ℝ → ℝ := fun v => ∫ u in (0 : ℝ)..v, y u
  let σ : ℝ → ℝ := fun v => B.s1 v - sriv v
  let dσ : ℝ → ℝ := fun v => B.x1 v - y v
  let σp : ℝ → ℝ := fun v => max (σ v) 0
  let dσp : ℝ → ℝ := fun v => if 0 < σ v then dσ v else 0
  have hm1_ne : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
  -- Step 0: Rival symmetry on `[0, 1]`
  have hsym := randomReserve_rival_symmetry M (HStar_continuous M).continuousOn
    (fun v hv => HStar_pos M hv.1) B hSR
  have hriv_sriv : ∀ j : Fin M.m, j ≠ 0 → ∀ v ∈ Icc (0 : ℝ) 1,
      rrSurplus M (HStar M) (effDist M B.θ j) v = sriv v := by
    intro j hj v hv
    dsimp only [sriv, y, q, G_n, rrSurplus, rrAlloc]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le hv.1] at hu
    rw [hsym j hj u ⟨hu.1, hu.2.trans hv.2⟩, sub_sub_cancel]
  -- Continuity and bounds on `T`, `q`, `y`, `sriv`, `σ`
  have hT_mem : ∀ v ∈ Icc (0 : ℝ) 1, T v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨sub_nonneg.mpr (effDist_le_one B.θ 0 hv.2), by linarith [effDist_nonneg B.θ 0 hv.2]⟩
  have hq_mem : ∀ v ∈ Icc (0 : ℝ) 1, q v ∈ Icc (0 : ℝ) 1 := by
    intro v hv
    have hr := hsym (rivalIdx M) (rivalIdx_ne_zero M) v hv
    dsimp only [q, Friv]; rw [← hr]
    exact ⟨sub_nonneg.mpr (effDist_le_one B.θ (rivalIdx M) hv.2),
      by linarith [effDist_nonneg B.θ (rivalIdx M) hv.2]⟩
  have hT_cont : ContinuousOn T (Icc 0 1) :=
    continuousOn_const.sub ((effDist_continuousOn B.θ 0).mono Icc_subset_Iic_self)
  have hq_eq_T : ∀ v : ℝ, q v = (1 - M.F v - T v) / ((M.m : ℝ) - 1) := by
    intro v; dsimp only [q, T, Friv, FrivOf]; field_simp [hm1_ne]; ring
  have hq_cont : ContinuousOn q (Icc 0 1) := by
    have heq : EqOn q (fun v => (1 - M.F v - T v) / ((M.m : ℝ) - 1)) (Icc 0 1) := fun v _ => hq_eq_T v
    exact (((continuousOn_const.sub (M.F_continuousOn_Iic.mono Icc_subset_Iic_self)).sub hT_cont).div_const _).congr heq
  have hy_cont : ContinuousOn y (Icc 0 1) :=
    (HStar_continuous M).continuousOn.mul ((continuousOn_const.sub hq_cont).pow (M.n - 1))
  have hsriv_cont : ContinuousOn sriv (Icc 0 1) := by
    have hion : IntegrableOn y (uIcc (0 : ℝ) 1) volume := by
      rw [uIcc_of_le zero_le_one]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hy_cont.intervalIntegrable_of_Icc zero_le_one)
    simpa only [uIcc_of_le zero_le_one] using intervalIntegral.continuousOn_primitive_interval hion
  have hσ_cont : ContinuousOn σ (Icc 0 1) := B.s1_continuous.continuousOn.sub hsriv_cont
  have hσp_cont : ContinuousOn σp (Icc 0 1) := ContinuousOn.sup hσ_cont continuousOn_const
  have hsriv_deriv : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt sriv (y v) v := by
    intro v hv
    have hint : IntervalIntegrable y volume 0 v :=
      (hy_cont.intervalIntegrable_of_Icc zero_le_one).mono_set
        (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ⟨hv.1.le, hv.2.le⟩)
    have hoo : ContinuousOn y (Ioo 0 1) := hy_cont.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hoo.stronglyMeasurableAtFilter isOpen_Ioo v hv)
      (hoo.continuousAt (Ioo_mem_nhds hv.1 hv.2))
  -- A.e. vanishing of `dσ` on `{σ = 0}`
  have hae_dσ_zero : ∀ᵐ v ∂volume, v ∈ Icc (0 : ℝ) 1 → σ v = 0 → dσ v = 0 := by
    let E : Set ℝ := {v ∈ Icc (0 : ℝ) 1 | σ v = 0}
    let Iso := {v ∈ E | ∃ δ > 0, Metric.ball v δ ∩ E = {v}}
    have hIso_null : volume Iso = 0 := (rr_countable_isolated_points E).measure_zero volume
    have hDiff_null : volume {v : ℝ | ¬ HasDerivAt B.s1 (B.x1 v) v} = 0 :=
      B.countable_not_hasDerivAt_s1.measure_zero volume
    have hne0 : ∀ᵐ v ∂volume, v ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hne1 : ∀ᵐ v ∂volume, v ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
    filter_upwards [compl_mem_ae_iff.mpr hIso_null, compl_mem_ae_iff.mpr hDiff_null, hne0, hne1]
      with v hv_niso hv_diff h0 h1 hv_mem hσ0
    have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hv_mem.1 (Ne.symm h0), lt_of_le_of_ne hv_mem.2 h1⟩
    have hv_diff' : HasDerivAt B.s1 (B.x1 v) v := of_not_not hv_diff
    have hσ_deriv : HasDerivAt σ (dσ v) v := hv_diff'.sub (hsriv_deriv v hv_oo)
    have hE_v : v ∈ E := ⟨hv_mem, hσ0⟩
    have hnot_iso : ¬ ∃ δ > 0, Metric.ball v δ ∩ E = {v} := fun h => hv_niso ⟨hE_v, h⟩
    push Not at hnot_iso
    -- Pick a sequence `u_k ∈ E \ {v}` converging to `v`
    have hex_seq : ∀ k : ℕ, ∃ u ∈ E, u ≠ v ∧ dist u v < 1 / ((k : ℝ) + 1) := by
      intro k
      have hδ : (0 : ℝ) < 1 / ((k : ℝ) + 1) := div_pos one_pos (by positivity)
      have hne_set := hnot_iso (1 / ((k : ℝ) + 1)) hδ
      by_contra hall; push Not at hall
      apply hne_set; ext u; simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
      constructor
      · rintro ⟨hd, huE⟩
        by_contra hne
        exact not_lt_of_ge (hall u huE hne) hd
      · rintro rfl; exact ⟨by simpa using hδ, hE_v⟩
    choose u huE huv hudist using hex_seq
    have htend_u : Tendsto u atTop (𝓝[≠] v) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨Metric.tendsto_atTop.mpr (fun ε hε => ?_), Filter.Eventually.of_forall huv⟩
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨K, fun k hk => ?_⟩
      have h1 : 1 / ((k : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hk' : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
        have hK' := (div_lt_iff₀ hε).mp hK
        nlinarith
      exact lt_trans (hudist k) h1
    have hslope : Tendsto (fun k => slope σ v (u k)) atTop (𝓝 (dσ v)) :=
      (hasDerivAt_iff_tendsto_slope.mp hσ_deriv).comp htend_u
    have hzero : (fun k => slope σ v (u k)) = fun _ => (0 : ℝ) := by
      ext k; rw [slope_def_field, (huE k).2, hσ0, sub_self, zero_div]
    rw [hzero] at hslope
    exact tendsto_nhds_unique hslope tendsto_const_nhds
  -- Integrability of `dσ` and `dσp` on `[0, 1]`
  have hdσ_int : IntervalIntegrable dσ volume 0 1 :=
    ((B.x1_mono.monotoneOn (uIcc (0 : ℝ) 1)).intervalIntegrable).sub
      (hy_cont.intervalIntegrable_of_Icc zero_le_one)
  -- Measurability & integrability of `dσp` on `[0, 1]`
  have hS_meas : MeasurableSet (Icc (0 : ℝ) 1 ∩ {v : ℝ | 0 < σ v}) := by
    obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hσ_cont (Ioi (0 : ℝ)) isOpen_Ioi
    change MeasurableSet (Icc (0 : ℝ) 1 ∩ σ ⁻¹' Ioi 0)
    rw [inter_comm, hU_eq, inter_comm]
    exact measurableSet_Icc.inter hU_open.measurableSet
  have hdσp_int : IntervalIntegrable dσp volume 0 1 := by
    have hcongr : EqOn ((Icc (0 : ℝ) 1 ∩ {v : ℝ | 0 < σ v}).indicator dσ) dσp (uIoc 0 1) := by
      intro v hv
      rw [uIoc_of_le zero_le_one] at hv
      have hv_icc : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
      by_cases hpos : 0 < σ v
      · simp [Set.indicator_of_mem (show v ∈ Icc (0 : ℝ) 1 ∩ {v | 0 < σ v} from ⟨hv_icc, hpos⟩), dσp, hpos]
      · simp [dσp, hpos]
    have hi : IntervalIntegrable ((Icc (0 : ℝ) 1 ∩ {v : ℝ | 0 < σ v}).indicator dσ) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hdσ_int).indicator hS_meas
    exact hi.congr (fun v hv => hcongr hv)
  -- `σp` is the indefinite integral of `dσp` on `[0, 1]`
  have hσp_eq : ∀ x y : ℝ, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
      σp y - σp x = ∫ u in x..y, dσp u := by
    intro x y hx hy
    have hsub_le : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        σp b - σp a = ∫ u in a..b, dσp u := by
      intro a b ha hb hab
      let dσp_r : ℝ → ℝ := fun v => if 0 < σ v then dσ v else if σ v = 0 then max (dσ v) 0 else 0
      have hae_r : EqOn (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (uIoc a b) := fun _ _ => rfl
      have hae_eq : ∀ᵐ v ∂(volume.restrict (uIoc a b)), dσp_r v = dσp v := by
        rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae_dσ_zero] with v hv hmem
        rw [uIoc_of_le hab] at hmem
        have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hmem.1.le, hmem.2.trans hb.2⟩
        dsimp only [dσp_r, dσp]
        by_cases hpos : 0 < σ v
        · simp [hpos]
        · by_cases h0 : σ v = 0
          · simp [h0, hv hv01 h0]
          · simp [hpos, h0]
      have hdσp_ab : IntervalIntegrable dσp volume a b :=
        hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ha hb)
      have hdσp_r_ab : IntervalIntegrable dσp_r volume a b :=
        hdσp_ab.congr_ae (ae_eq_symm hae_eq)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := σp) (f' := dσp_r)
        (hσp_cont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha.1 hb.2))
        (fun v hv => by
          rw [min_eq_left hab, max_eq_right hab] at hv
          have hv_oo : v ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha.1 hv.1, lt_of_lt_of_le hv.2 hb.2⟩
          have hd_σ : HasDerivWithinAt σ (dσ v) (Ioi v) v :=
            (B.s1_hasDerivWithinAt_Ioi v).sub (hsriv_deriv v hv_oo).hasDerivWithinAt
          exact hasDerivWithinAt_max_zero hd_σ)
        hdσp_r_ab
      rw [← hftc]
      exact (intervalIntegral.integral_congr_ae (by
        have h1 := (ae_restrict_iff' measurableSet_uIoc).mp hae_eq
        filter_upwards [h1] with v hv hmem; exact (hv hmem).symm)).symm
    rcases le_total x y with hxy | hyx
    · exact hsub_le x y hx hy hxy
    · rw [intervalIntegral.integral_symm, ← hsub_le y x hy hx hyx]; ring
  -- A.e. SR simplification of `σ`-terms on `[M.a, 1]`
  have hae_sr_σ : ∀ᵐ v ∂volume, v ∈ Icc M.a 1 →
      (v * dσ v - σ v) * B.θ.θ 0 v * M.f v = (v * dσp v - σp v) * M.f v ∧
      dσ v * (B.θ.θ 0 v * M.f v) = dσp v * M.f v := by
    have hSR_ae := (ae_restrict_iff' measurableSet_Icc).mp hSR
    filter_upwards [hSR_ae, hae_dσ_zero] with v hvSR hv_dσ0 hv_icc
    have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨M.ha0.trans hv_icc.1, hv_icc.2⟩
    rcases lt_trichotomy (σ v) 0 with hneg | hzero | hpos
    · -- `σ v < 0` ⇒ `θ_0 v = 0`, `σp v = 0`, `dσp v = 0`
      have hθ0 : B.θ.θ 0 v = 0 := by
        by_contra hne
        have hpos0 : 0 < B.θ.θ 0 v := lt_of_le_of_ne (B.θ.hnonneg 0 v) (Ne.symm hne)
        have hle := (hvSR hv_icc).1 hpos0 (rivalIdx M) (rivalIdx_ne_zero M)
        rw [hriv_sriv (rivalIdx M) (rivalIdx_ne_zero M) v hv01] at hle
        dsimp only [σ] at hneg; linarith
      have hσp0 : σp v = 0 := max_eq_right hneg.le
      have hdσp0 : dσp v = 0 := ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hneg.le))
      simp [hθ0, hσp0, hdσp0]
    · -- `σ v = 0` ⇒ `dσ v = 0`, `σp v = 0`, `dσp v = 0`
      have hd0 : dσ v = 0 := hv_dσ0 hv01 hzero
      have hσp0 : σp v = 0 := by simp [σp, hzero]
      have hdσp0 : dσp v = 0 := by simp [dσp, hzero]
      simp [hzero, hd0, hσp0, hdσp0]
    · -- `σ v > 0` ⇒ `θ_0 v = 1`, `σp v = σ v`, `dσp v = dσ v`
      have hriv0 : ∀ j : Fin M.m, j ≠ 0 → B.θ.θ j v = 0 := by
        intro j hj
        by_contra hne
        have hle := ((hvSR hv_icc).2 j hj (lt_of_le_of_ne (B.θ.hnonneg j v) (Ne.symm hne))).1
        rw [hriv_sriv j hj v hv01] at hle
        dsimp only [σ] at hpos; linarith
      have hsum := B.θ.hsum v hv_icc
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin M.m))] at hsum
      have hrest0 : ∑ j ∈ Finset.univ.erase (0 : Fin M.m), B.θ.θ j v = 0 :=
        Finset.sum_eq_zero (fun j hj => hriv0 j (Finset.ne_of_mem_erase hj))
      have hθ1 : B.θ.θ 0 v = 1 := by linarith
      have hσp1 : σp v = σ v := max_eq_left hpos.le
      have hdσp1 : dσp v = dσ v := ite_eq_left_iff.mpr (fun h => absurd hpos h)
      simp [hθ1, hσp1, hdσp1]
  -- Step 1: Decompose `B.sellerRev / M.n` into `∫_0^1 Φ(v, q(v)) + ∫_a^1 (v dσp - σp) f`
  have hi_vy_sriv : IntervalIntegrable (fun v => (v * y v - sriv v) * B.θ.θ 0 v * M.f v) volume 0 1 := by
    have hc : ContinuousOn (fun v => v * y v - sriv v) (Icc 0 1) := (continuousOn_id.mul hy_cont).sub hsriv_cont
    exact ((B.θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).continuousOn_mul
      (by rw [uIcc_of_le zero_le_one]; exact hc)).congr (fun v _ => by ring)
  have hi_dσ_σ : IntervalIntegrable (fun v => (v * dσ v - σ v) * B.θ.θ 0 v * M.f v) volume 0 1 := by
    have hi_dσθf : IntervalIntegrable (fun v => v * dσ v * (B.θ.θ 0 v * M.f v)) volume 0 1 := by
      have hw := (B.θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hmeas : AEStronglyMeasurable (fun v => v * dσ v * (B.θ.θ 0 v * M.f v)) (volume.restrict (Ioc 0 1)) :=
        (continuous_id.aestronglyMeasurable.mul hdσ_int.1.aestronglyMeasurable).mul hw.aestronglyMeasurable
      refine (hw.const_mul 2).mono' hmeas ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun v hv => ?_
      have hx1 := B.x1_mem_Icc v
      have hy_nn : 0 ≤ y v := mul_nonneg (HStar_nonneg M v) (pow_nonneg (sub_nonneg.mpr (hq_mem v ⟨hv.1.le, hv.2⟩).2) _)
      have hy_le1 : y v ≤ 1 := by
        have hG1 : G_n M (q v) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr (hq_mem v ⟨hv.1.le, hv.2⟩).2) (by linarith [(hq_mem v ⟨hv.1.le, hv.2⟩).1])
        calc HStar M v * G_n M (q v) ≤ HStar M v * 1 :=
              mul_le_mul_of_nonneg_left hG1 (HStar_nonneg M v)
          _ ≤ 1 := by linarith [HStar_le_one M v]
      have hdσ_abs : |dσ v| ≤ 2 := by
        dsimp only [dσ]; rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2]
      have hwnn : 0 ≤ B.θ.θ 0 v * M.f v := mul_nonneg (B.θ.hnonneg 0 v) (M.f_nonneg_Iic hv.2)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hv.1.le, abs_of_nonneg hwnn]
      have h1 : v * |dσ v| ≤ 2 := by nlinarith [hv.1, hv.2]
      nlinarith
    have hi_σθf : IntervalIntegrable (fun v => σ v * (B.θ.θ 0 v * M.f v)) volume 0 1 :=
      (B.θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).continuousOn_mul
        (by rw [uIcc_of_le zero_le_one]; exact hσ_cont)
    exact (hi_dσθf.sub hi_σθf).congr (fun v _ => by ring)
  have hi_σp_f : IntervalIntegrable (fun v => (v * dσp v - σp v) * M.f v) volume M.a 1 := by
    have h1 : IntervalIntegrable (fun v => v * dσp v * M.f v) volume M.a 1 := by
      have h1' : IntervalIntegrable (fun v => (v * M.f v) * dσp v) volume M.a 1 :=
        (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_left M.ha0)).continuousOn_mul
          (by rw [uIcc_of_le M.ha1.le]; exact continuousOn_id.mul M.hf_cont)
      exact h1'.congr (fun v _ => by ring)
    have h2 : IntervalIntegrable (fun v => σp v * M.f v) volume M.a 1 :=
      ((hσp_cont.mono (Icc_subset_Icc_left M.ha0)).mul M.hf_cont).intervalIntegrable_of_Icc M.ha1.le
    exact (h1.sub h2).congr (fun v _ => by ring)
  have hstep1 : B.sellerRev / (M.n : ℝ) =
      (∫ v in (0 : ℝ)..1, Phi M v (q v)) + ∫ v in M.a..1, (v * dσp v - σp v) * M.f v := by
    rw [(bic_x1_eq_ae_and_rev M B).2, mul_div_cancel_left₀ _ M.n_pos_real.ne']
    have hpad : ∫ v in M.a..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v =
        ∫ v in (0 : ℝ)..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v := by
      have htot_int : IntervalIntegrable (fun v => (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v) volume 0 1 :=
        (hi_vy_sriv.add hi_dσ_σ).congr (fun v _ => by dsimp only [dσ, σ]; ring)
      have h0a : ∫ v in (0 : ℝ)..M.a, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v = 0 := by
        have hcongr : ∫ v in (0 : ℝ)..M.a, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v =
            ∫ _ in (0 : ℝ)..M.a, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with v hv hmem
          rw [uIoc_of_le M.ha0] at hmem
          rw [M.hf_below v (lt_of_le_of_ne hmem.2 hv), mul_zero]
        rw [hcongr]; simp
      have h1_0a : IntervalIntegrable (fun v => (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v) volume 0 M.a :=
        htot_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le M.ha0]; exact Icc_subset_Icc_right M.ha1.le)
      have h2_a1 : IntervalIntegrable (fun v => (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v) volume M.a 1 :=
        htot_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_left M.ha0)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1_0a h2_a1
      linarith
    rw [hpad]
    have hsplit : ∫ v in (0 : ℝ)..1, (v * B.x1 v - B.s1 v) * B.θ.θ 0 v * M.f v =
        (∫ v in (0 : ℝ)..1, (v * y v - sriv v) * B.θ.θ 0 v * M.f v) +
        ∫ v in (0 : ℝ)..1, (v * dσ v - σ v) * B.θ.θ 0 v * M.f v := by
      rw [← intervalIntegral.integral_add hi_vy_sriv hi_dσ_σ]
      exact intervalIntegral.integral_congr (fun v _ => by dsimp only [dσ, σ]; ring)
    rw [hsplit, rr_step1_ibp M B.θ]
    congr 1
    have h0a_σ : ∫ v in (0 : ℝ)..M.a, (v * dσ v - σ v) * B.θ.θ 0 v * M.f v = 0 := by
      have hcongr : ∫ v in (0 : ℝ)..M.a, (v * dσ v - σ v) * B.θ.θ 0 v * M.f v =
          ∫ _ in (0 : ℝ)..M.a, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ v ∂volume, v ≠ M.a := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with v hv hmem
        rw [uIoc_of_le M.ha0] at hmem
        rw [M.hf_below v (lt_of_le_of_ne hmem.2 hv), mul_zero]
      rw [hcongr]; simp
    have hi_dσ_0a : IntervalIntegrable (fun v => (v * dσ v - σ v) * B.θ.θ 0 v * M.f v) volume 0 M.a :=
      hi_dσ_σ.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le M.ha0]; exact Icc_subset_Icc_right M.ha1.le)
    have hi_dσ_a1 : IntervalIntegrable (fun v => (v * dσ v - σ v) * B.θ.θ 0 v * M.f v) volume M.a 1 :=
      hi_dσ_σ.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le M.ha1.le]; exact Icc_subset_Icc_left M.ha0)
    have hadd_σ := intervalIntegral.integral_add_adjacent_intervals hi_dσ_0a hi_dσ_a1
    rw [← hadd_σ, h0a_σ, zero_add]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae_sr_σ] with v hv hmem
    rw [uIoc_of_le M.ha1.le] at hmem
    exact (hv ⟨hmem.1.le, hmem.2⟩).1
  -- Integrability of `Phi M v (q v)` and `Phi M v (Q M v)` on `[0, 1]`
  have hPhi_int : ∀ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) →
      IntervalIntegrable (fun v => Phi M v (r v)) volume 0 1 := by
    intro r hr
    have h1 : IntervalIntegrable (fun v => HStar M v * (((M.m : ℝ) - 1) * r v - (1 - M.F v)) * G_n M (r v)) volume 0 1 :=
      (((HStar_continuous M).continuousOn.mul
        ((continuousOn_const.mul hr).sub (continuousOn_const.sub (M.F_continuousOn_Iic.mono Icc_subset_Iic_self)))).mul
        ((continuousOn_const.sub hr).pow (M.n - 1))).intervalIntegrable_of_Icc zero_le_one
    have h2 : IntervalIntegrable (fun v => HStar M v * (v * M.f v) * G_n M (r v)) volume 0 1 := by
      have h2' : IntervalIntegrable (fun v => (HStar M v * v * G_n M (r v)) * M.f v) volume 0 1 :=
        (M.f_intervalIntegrable zero_le_one le_rfl).continuousOn_mul
          (by rw [uIcc_of_le zero_le_one]
              exact ((HStar_continuous M).continuousOn.mul continuousOn_id).mul
                ((continuousOn_const.sub hr).pow (M.n - 1)))
      exact h2'.congr (fun v _ => by ring)
    have h3 : IntervalIntegrable (fun v => ((M.m : ℝ) - 1) * (HStar M v + v * hStar M v) * Γ_n M (r v)) volume 0 1 := by
      have hHv : IntervalIntegrable (fun v => HStar M v + v * hStar M v) volume 0 1 :=
        ((HStar_continuous M).continuousOn.intervalIntegrable).add
          (mul_hStar_intervalIntegrable M ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
      have hΓc : ContinuousOn (fun v => ((M.m : ℝ) - 1) * Γ_n M (r v)) (Icc 0 1) :=
        continuousOn_const.mul ((continuousOn_const.sub ((continuousOn_const.sub hr).pow M.n)).div_const _)
      exact (hHv.mul_continuousOn (by rw [uIcc_of_le zero_le_one]; exact hΓc)).congr (fun v _ => by ring)
    exact ((h1.add h2).sub h3).congr (fun v _ => by unfold Phi; ring)
  have hPhi_q_int := hPhi_int q hq_cont
  have hPhi_Q_int := hPhi_int (Q M) ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self)
  -- Step 2: Below `rrVStar M`
  have hstep2 : ∫ v in (0 : ℝ)..(rrVStar M), Phi M v (q v) ≤ ∫ v in (0 : ℝ)..(rrVStar M), Phi M v (Q M v) := by
    refine intervalIntegral.integral_mono_ae_restrict (rrVStar_pos M).le
      (hPhi_q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_pos M).le]; exact Icc_subset_Icc_right (rrVStar_mem_Icc M).2))
      (hPhi_Q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_pos M).le]; exact Icc_subset_Icc_right (rrVStar_mem_Icc M).2)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ v ∂volume, v ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
    have hnev : ∀ᵐ v ∂volume, v ≠ rrVStar M := by simp [ae_iff, measure_singleton]
    filter_upwards [hne0, hnev] with v h0 hv hmem
    exact Phi_le_at_Q_below_rrVStar M hP2 (lt_of_le_of_ne hmem.1 (Ne.symm h0)) (lt_of_le_of_ne hmem.2 hv)
      (hq_mem v ⟨hmem.1, hmem.2.trans (rrVStar_mem_Icc M).2⟩)
  -- Step 3: Above `rrVStar M` using Border + concavity of `Γ` + `integral_mul_nonneg_of_tail_nonneg`
  let g3 : ℝ → ℝ := fun u => (G_n M (Q M u) - G_n M (q u)) * M.f u - dσp u * M.f u
  have hg3_int : IntervalIntegrable g3 volume (rrVStar M) 1 := by
    have h1 : IntervalIntegrable (fun u => (G_n M (Q M u) - G_n M (q u)) * M.f u) volume (rrVStar M) 1 := by
      have hc : ContinuousOn (fun u => (G_n M (Q M u) - G_n M (q u)) * M.f u) (Icc (rrVStar M) 1) :=
        ((((continuousOn_const.sub ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self)).pow (M.n - 1)).sub
          ((continuousOn_const.sub hq_cont).pow (M.n - 1))).mono (Icc_subset_Icc_left (rrVStar_pos M).le)).mul
          (M.hf_cont.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1))
      exact hc.intervalIntegrable_of_Icc (rrVStar_mem_Icc M).2
    have h2 : IntervalIntegrable (fun u => dσp u * M.f u) volume (rrVStar M) 1 :=
      (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                             exact Icc_subset_Icc_left (rrVStar_pos M).le)).mul_continuousOn
        (by rw [uIcc_of_le (rrVStar_mem_Icc M).2]; exact M.hf_cont.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1))
    exact h1.sub h2
  -- Show `∫_t^1 g3 u ≥ 0` for all `t ∈ [rrVStar M, 1]`
  have hg3_tail : ∀ t ∈ Icc (rrVStar M) 1, 0 ≤ ∫ u in t..1, g3 u := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (rrVStar_pos M) ht.1
    have ht_icc : t ∈ Icc M.a 1 := ⟨(rrVStar_mem_Icc M).1.trans ht.1, ht.2⟩
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht.2⟩
    have hbd := bic_border_of_pos M B ht0 ht_icc
    have hbd_Γ : ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) ≤ Γ_n M (T t) := by
      unfold Γ_n; dsimp only [T, F1]; rwa [sub_sub_cancel]
    -- `m * Γ(Q(t)) = ∫_t^1 G(Q(u)) * f(u)`
    have hQ_Γ : (M.m : ℝ) * Γ_n M (Q M t) = ∫ u in t..1, G_n M (Q M u) * M.f u := by
      have hd : ∀ u ∈ Ioo t 1, HasDerivAt (fun x => (M.m : ℝ) * Γ_n M (Q M x)) (-(G_n M (Q M u) * M.f u)) u := by
        intro u hu
        have hu_oo : u ∈ Ioo M.a 1 := ⟨lt_of_le_of_lt ht_icc.1 hu.1, hu.2⟩
        have hdQ : HasDerivAt (Q M) (-M.f u / (M.m : ℝ)) u := by
          unfold Q
          simpa [Pi.sub_def] using ((hasDerivAt_const u (1 : ℝ)).sub (M.hF_deriv_open u hu_oo)).div_const (M.m : ℝ)
        have hcomp := ((Γ_n_hasDerivAt M (Q M u)).comp u hdQ).const_mul (M.m : ℝ)
        convert hcomp using 1
        · rfl
        · field_simp [M.m_pos_real.ne']
      have hc_QΓ : ContinuousOn (fun x => (M.m : ℝ) * Γ_n M (Q M x)) (Icc t 1) :=
        continuousOn_const.mul ((continuousOn_const.sub
          ((continuousOn_const.sub ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self)).pow M.n)).div_const _)
      have hi_GQf : IntervalIntegrable (fun u => -(G_n M (Q M u) * M.f u)) volume t 1 :=
        ((((continuousOn_const.sub ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self)).pow (M.n - 1)).mul
          (M.hf_cont.mono (Icc_subset_Icc_left ht_icc.1))).neg).intervalIntegrable_of_Icc ht.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 hc_QΓ hd hi_GQf
      rw [Q_one, Γ_n_zero, mul_zero, zero_sub, intervalIntegral.integral_neg] at hftc
      linarith
    -- `(m - 1) * Γ(q(t)) = ∫_t^1 G(q(u)) * (1 - θ_0(u)) * f(u)`
    have hq_Γ : ((M.m : ℝ) - 1) * Γ_n M (q t) = ∫ u in t..1, G_n M (q u) * ((1 - B.θ.θ 0 u) * M.f u) := by
      let dq : ℝ → ℝ := fun u => (B.θ.θ 0 u - 1) * M.f u / ((M.m : ℝ) - 1)
      have hdq_int : IntervalIntegrable dq volume 0 1 :=
        (((B.θ.mul_f_intervalIntegrable 0 zero_le_one le_rfl).sub
          (M.f_intervalIntegrable zero_le_one le_rfl)).div_const ((M.m : ℝ) - 1)).congr (fun u _ => by dsimp only [dq]; ring)
      have hq_sub : ∀ x ∈ Icc (0 : ℝ) 1, q x - q 0 = ∫ u in (0 : ℝ)..x, dq u := by
        intro x hx
        rw [hq_eq_T x, hq_eq_T 0]
        have hF := M.integral_f zero_le_one hx.2
        have hi1 := B.θ.mul_f_intervalIntegrable 0 zero_le_one hx.2
        have hi2 := M.f_intervalIntegrable zero_le_one hx.2
        have hcongr : ∫ u in (0 : ℝ)..x, dq u =
            ((∫ u in (0 : ℝ)..x, B.θ.θ 0 u * M.f u) - ∫ u in (0 : ℝ)..x, M.f u) / ((M.m : ℝ) - 1) := by
          rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_div]
          exact intervalIntegral.integral_congr (fun u _ => by dsimp only [dq]; ring)
        rw [hcongr, hF, ← effDist_sub B.θ 0 zero_le_one hx.2]
        dsimp only [T, F1]; field_simp [hm1_ne]; ring
      have hpow_sub : ∀ (k : ℕ) (x : ℝ), x ∈ Icc (0 : ℝ) 1 →
          (1 - q x) ^ k - (1 - q 0) ^ k = ∫ u in (0 : ℝ)..x, (k : ℝ) * (1 - q u) ^ (k - 1) * (-dq u) := by
        intro k; induction k with
        | zero => intro _ _; simp
        | succ k ih =>
          intro x hx
          have h1q_c : ContinuousOn (fun u => 1 - q u) (Icc 0 x) :=
            (continuousOn_const.sub hq_cont).mono (Icc_subset_Icc_right hx.2)
          have hdq_x : IntervalIntegrable (fun u => -dq u) volume 0 x :=
            (hdq_int.mono_set (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).neg
          have hih_i : IntervalIntegrable (fun u => (k : ℝ) * (1 - q u) ^ (k - 1) * (-dq u)) volume 0 x :=
            hdq_x.continuousOn_mul (by rw [uIcc_of_le hx.1]; exact continuousOn_const.mul (h1q_c.pow (k - 1)))
          have hprod := vs_indef_integral_mul_sub hx.1 hdq_x hih_i h1q_c (h1q_c.pow k)
            (fun w hw => by rw [intervalIntegral.integral_neg, ← hq_sub w ⟨hw.1, hw.2.trans hx.2⟩]; ring)
            (fun w hw => ih w ⟨hw.1, hw.2.trans hx.2⟩)
          dsimp only [Pi.pow_apply] at hprod
          have hlhs : (1 - q x) ^ (k + 1) - (1 - q 0) ^ (k + 1) =
              (1 - q x) * (1 - q x) ^ k - (1 - q 0) * (1 - q 0) ^ k := by simp [pow_succ']
          rw [hlhs, hprod]
          refine intervalIntegral.integral_congr (fun u _ => ?_)
          cases k with
          | zero => simp
          | succ k' => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rw [pow_succ']; ring
      have hΓq_eq : ∀ x ∈ Icc (0 : ℝ) 1, Γ_n M (q x) - Γ_n M (q 0) = ∫ u in (0 : ℝ)..x, G_n M (q u) * dq u := by
        intro x hx
        have hp := hpow_sub M.n x hx
        unfold Γ_n G_n
        have hn : (M.n : ℝ) ≠ 0 := M.n_pos_real.ne'
        have hcongr : ∫ u in (0 : ℝ)..x, (1 - q u) ^ (M.n - 1) * dq u =
            -(∫ u in (0 : ℝ)..x, (M.n : ℝ) * (1 - q u) ^ (M.n - 1) * (-dq u)) / (M.n : ℝ) := by
          rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_div]
          exact intervalIntegral.integral_congr (fun u _ => by field_simp [hn])
        rw [hcongr, ← hp]; field_simp [hn]; ring
      have hG_dq_int : IntervalIntegrable (fun u => G_n M (q u) * dq u) volume 0 1 :=
        hdq_int.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact (continuousOn_const.sub hq_cont).pow (M.n - 1))
      have hG_dq_0t : IntervalIntegrable (fun u => G_n M (q u) * dq u) volume 0 t :=
        hG_dq_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht0.le]; exact Icc_subset_Icc_right ht.2)
      have hG_dq_t1 : IntervalIntegrable (fun u => G_n M (q u) * dq u) volume t 1 :=
        hG_dq_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht0.le)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hG_dq_0t hG_dq_t1
      have hq1 : q 1 = 0 := by rw [hq_eq_T 1, M.hF_1]; simp [T, F1, vs_effDist_one]
      have hdiff : -Γ_n M (q t) = ∫ u in t..1, G_n M (q u) * dq u := by
        have h1 := hΓq_eq 1 ⟨zero_le_one, le_rfl⟩
        have ht' := hΓq_eq t ht01
        rw [hq1, Γ_n_zero] at h1
        linarith
      have hmul : ((M.m : ℝ) - 1) * Γ_n M (q t) = ∫ u in t..1, -(((M.m : ℝ) - 1) * (G_n M (q u) * dq u)) := by
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, ← hdiff]; ring
      rw [hmul]
      exact intervalIntegral.integral_congr (fun u _ => by dsimp only [dq]; field_simp [hm1_ne]; ring)
    -- Combine `hbd_Γ`, `Γ_n_jensen`, `hQ_Γ`, and `hq_Γ`!
    have hjensen : Γ_n M (T t) + ((M.m : ℝ) - 1) * Γ_n M (q t) ≤ (M.m : ℝ) * Γ_n M (Q M t) := by
      refine Γ_n_jensen M (hT_mem t ht01) (hq_mem t ht01) ⟨Q_nonneg M ht.2, Q_le_one M ht.2⟩ ?_
      rw [hq_eq_T t]; unfold Q; field_simp [hm1_ne, M.m_pos_real.ne']; ring
    have hi_Gq_θ : IntervalIntegrable (fun u => G_n M (q u) * (B.θ.θ 0 u * M.f u)) volume t 1 :=
      (B.θ.mul_f_intervalIntegrable 0 ht.2 le_rfl).continuousOn_mul
        (by rw [uIcc_of_le ht.2]; exact ((continuousOn_const.sub hq_cont).pow (M.n - 1)).mono (Icc_subset_Icc_left ht0.le))
    have hi_Gq_1θ : IntervalIntegrable (fun u => G_n M (q u) * ((1 - B.θ.θ 0 u) * M.f u)) volume t 1 := by
      have h1' : IntervalIntegrable (fun u => G_n M (q u) * (M.f u - B.θ.θ 0 u * M.f u)) volume t 1 :=
        ((M.f_intervalIntegrable ht.2 le_rfl).sub (B.θ.mul_f_intervalIntegrable 0 ht.2 le_rfl)).continuousOn_mul
          (by rw [uIcc_of_le ht.2]; exact ((continuousOn_const.sub hq_cont).pow (M.n - 1)).mono (Icc_subset_Icc_left ht0.le))
      exact h1'.congr (fun u _ => by ring)
    have hi_dσ_θ : IntervalIntegrable (fun u => dσ u * (B.θ.θ 0 u * M.f u)) volume t 1 := by
      have hi_dσp_f : IntervalIntegrable (fun u => dσp u * M.f u) volume t 1 :=
        (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht0.le)).mul_continuousOn
          (by rw [uIcc_of_le ht.2]; exact M.hf_cont.mono (Icc_subset_Icc_left ht_icc.1))
      refine hi_dσp_f.congr_ae ?_
      change ∀ᵐ u ∂(volume.restrict (uIoc t 1)), dσp u * M.f u = dσ u * (B.θ.θ 0 u * M.f u)
      rw [ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hae_sr_σ] with u hu hmem
      rw [uIoc_of_le ht.2] at hmem
      exact (hu ⟨ht_icc.1.trans hmem.1.le, hmem.2⟩).2.symm
    have hsplit_bd : ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) =
        (∫ u in t..1, G_n M (q u) * (B.θ.θ 0 u * M.f u)) + ∫ u in t..1, dσp u * M.f u := by
      have h1 : ∫ u in t..1, B.x1 u * (B.θ.θ 0 u * M.f u) =
          ∫ u in t..1, (G_n M (q u) * (B.θ.θ 0 u * M.f u) + dσ u * (B.θ.θ 0 u * M.f u)) := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [uIcc_of_le ht.2] at hu
        have hH1 : HStar M u = 1 := HStar_of_rrVStar_le M (ht.1.trans hu.1)
        dsimp only [dσ, y]; rw [hH1, one_mul]; ring
      rw [h1, intervalIntegral.integral_add hi_Gq_θ hi_dσ_θ]
      congr 1
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_sr_σ] with u hu hmem
      rw [uIoc_of_le ht.2] at hmem
      exact (hu ⟨ht_icc.1.trans hmem.1.le, hmem.2⟩).2
    have hsum_Gq : (∫ u in t..1, G_n M (q u) * (B.θ.θ 0 u * M.f u)) +
        (∫ u in t..1, G_n M (q u) * ((1 - B.θ.θ 0 u) * M.f u)) =
        ∫ u in t..1, G_n M (q u) * M.f u := by
      rw [← intervalIntegral.integral_add hi_Gq_θ hi_Gq_1θ]
      exact intervalIntegral.integral_congr (fun u _ => by ring)
    have hi_GQf : IntervalIntegrable (fun u => G_n M (Q M u) * M.f u) volume t 1 :=
      (((continuousOn_const.sub ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self)).pow (M.n - 1)).mul
        (M.hf_cont.mono (Icc_subset_Icc_left ht_icc.1))).intervalIntegrable_of_Icc ht.2
    have hi_Gqf : IntervalIntegrable (fun u => G_n M (q u) * M.f u) volume t 1 :=
      ((((continuousOn_const.sub hq_cont).pow (M.n - 1)).mono (Icc_subset_Icc_left ht0.le)).mul
        (M.hf_cont.mono (Icc_subset_Icc_left ht_icc.1))).intervalIntegrable_of_Icc ht.2
    have hi_dσpf : IntervalIntegrable (fun u => dσp u * M.f u) volume t 1 :=
      (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht0.le)).mul_continuousOn
        (by rw [uIcc_of_le ht.2]; exact M.hf_cont.mono (Icc_subset_Icc_left ht_icc.1))
    have hg3_eq : ∫ u in t..1, g3 u =
        (∫ u in t..1, G_n M (Q M u) * M.f u) - (∫ u in t..1, G_n M (q u) * M.f u) -
        ∫ u in t..1, dσp u * M.f u := by
      rw [← intervalIntegral.integral_sub hi_GQf hi_Gqf, ← intervalIntegral.integral_sub (hi_GQf.sub hi_Gqf) hi_dσpf]
      exact intervalIntegral.integral_congr (fun u _ => by dsimp only [g3]; ring)
    linarith
  have habel := integral_mul_nonneg_of_tail_nonneg (rrVStar_mem_Icc M).2
    ((psi_continuousOn M).mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1))
    hP1
    (psi_rrVStar_nonneg M) hg3_int hg3_tail
  have hi_psi_GQq : IntervalIntegrable (fun v => M.psi v * ((G_n M (Q M v) - G_n M (q v)) * M.f v)) volume (rrVStar M) 1 := by
    have hc : ContinuousOn (fun v => M.psi v * ((G_n M (Q M v) - G_n M (q v)) * M.f v)) (Icc (rrVStar M) 1) :=
      ((psi_continuousOn M).mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1)).mul
        (((((continuousOn_const.sub ((Q_continuousOn_Iic M).mono Icc_subset_Iic_self)).pow (M.n - 1)).sub
          ((continuousOn_const.sub hq_cont).pow (M.n - 1))).mono (Icc_subset_Icc_left (rrVStar_pos M).le)).mul
          (M.hf_cont.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1)))
    exact hc.intervalIntegrable_of_Icc (rrVStar_mem_Icc M).2
  have hi_psi_dσp : IntervalIntegrable (fun v => M.psi v * dσp v * M.f v) volume (rrVStar M) 1 := by
    have h1' : IntervalIntegrable (fun v => (M.psi v * M.f v) * dσp v) volume (rrVStar M) 1 :=
      (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                             exact Icc_subset_Icc_left (rrVStar_pos M).le)).continuousOn_mul
        (by rw [uIcc_of_le (rrVStar_mem_Icc M).2]
            exact ((psi_continuousOn M).mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1)).mul
              (M.hf_cont.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1)))
    exact h1'.congr (fun v _ => by ring)
  have hstep3 : ∫ v in (rrVStar M)..1, Phi M v (q v) ≤
      (∫ v in (rrVStar M)..1, Phi M v (Q M v)) - ∫ v in (rrVStar M)..1, M.psi v * dσp v * M.f v := by
    have hpt : ∫ v in (rrVStar M)..1, (Phi M v (q v) + M.psi v * ((G_n M (Q M v) - G_n M (q v)) * M.f v)) ≤
        ∫ v in (rrVStar M)..1, Phi M v (Q M v) := by
      refine intervalIntegral.integral_mono_on (rrVStar_mem_Icc M).2
        ((hPhi_q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                                  exact Icc_subset_Icc_left (rrVStar_pos M).le)).add hi_psi_GQq)
        (hPhi_Q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                                 exact Icc_subset_Icc_left (rrVStar_pos M).le)) ?_
      intro v hv
      have := Phi_sub_psi_le_at_Q_above_rrVStar M hv (hq_mem v ⟨(rrVStar_pos M).le.trans hv.1, hv.2⟩)
      linarith
    have habel_split : ∫ v in (rrVStar M)..1, M.psi v * g3 v =
        (∫ v in (rrVStar M)..1, M.psi v * ((G_n M (Q M v) - G_n M (q v)) * M.f v)) -
        ∫ v in (rrVStar M)..1, M.psi v * dσp v * M.f v := by
      rw [← intervalIntegral.integral_sub hi_psi_GQq hi_psi_dσp]
      exact intervalIntegral.integral_congr (fun v _ => by dsimp only [g3]; ring)
    rw [intervalIntegral.integral_add
      (hPhi_q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                               exact Icc_subset_Icc_left (rrVStar_pos M).le)) hi_psi_GQq] at hpt
    linarith
  -- Step 4: `(∫_a^1 (v dσp - σp) f) - (∫_{v*}^1 ψ dσp f) ≤ 0`
  have hstep4 : (∫ v in M.a..1, (v * dσp v - σp v) * M.f v) -
      ∫ v in (rrVStar M)..1, M.psi v * dσp v * M.f v ≤ 0 := by
    have hi_σp_av : IntervalIntegrable (fun v => (v * dσp v - σp v) * M.f v) volume M.a (rrVStar M) :=
      hi_σp_f.mono_set (by rw [uIcc_of_le M.ha1.le, uIcc_of_le (rrVStar_mem_Icc M).1]
                           exact Icc_subset_Icc_right (rrVStar_mem_Icc M).2)
    have hi_σp_v1 : IntervalIntegrable (fun v => (v * dσp v - σp v) * M.f v) volume (rrVStar M) 1 :=
      hi_σp_f.mono_set (by rw [uIcc_of_le M.ha1.le, uIcc_of_le (rrVStar_mem_Icc M).2]
                           exact Icc_subset_Icc_left (rrVStar_mem_Icc M).1)
    have hsplit_a := intervalIntegral.integral_add_adjacent_intervals hi_σp_av hi_σp_v1
    -- Above `rrVStar M`: `≤ -Q(v*) * σp(v*)`
    have habove : (∫ v in (rrVStar M)..1, (v * dσp v - σp v) * M.f v) -
        (∫ v in (rrVStar M)..1, M.psi v * dσp v * M.f v) ≤ -Q M (rrVStar M) * σp (rrVStar M) := by
      have hcomb : (∫ v in (rrVStar M)..1, (v * dσp v - σp v) * M.f v) -
          (∫ v in (rrVStar M)..1, M.psi v * dσp v * M.f v) =
          ∫ v in (rrVStar M)..1, (Q M v * dσp v - σp v * M.f v) := by
        rw [← intervalIntegral.integral_sub hi_σp_v1 hi_psi_dσp]
        refine intervalIntegral.integral_congr (fun v hv => ?_)
        rw [uIcc_of_le (rrVStar_mem_Icc M).2] at hv
        have hpf := Q_sub_vf_eq_neg_f_psi M ⟨(rrVStar_mem_Icc M).1.trans hv.1, hv.2⟩
        linear_combination -dσp v * hpf
      rw [hcomb]
      have hibp_Q := vs_indef_integral_mul_sub (rrVStar_mem_Icc M).2
        ((M.f_intervalIntegrable (rrVStar_mem_Icc M).2 le_rfl).neg.div_const (M.m : ℝ))
        (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                               exact Icc_subset_Icc_left (rrVStar_pos M).le))
        ((Q_continuousOn_Iic M).mono (fun _ hv => hv.2))
        (hσp_cont.mono (Icc_subset_Icc_left (rrVStar_pos M).le))
        (fun x hx => Q_sub M (rrVStar_mem_Icc M).2 hx.2)
        (fun x hx => hσp_eq (rrVStar M) x ⟨(rrVStar_pos M).le, (rrVStar_mem_Icc M).2⟩ ⟨(rrVStar_pos M).le.trans hx.1, hx.2⟩)
      rw [Q_one, zero_mul, zero_sub] at hibp_Q
      have hi1 : IntervalIntegrable (fun v => Q M v * dσp v - σp v * M.f v) volume (rrVStar M) 1 := by
        have hQd : IntervalIntegrable (fun v => Q M v * dσp v) volume (rrVStar M) 1 :=
          (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                                 exact Icc_subset_Icc_left (rrVStar_pos M).le)).continuousOn_mul
            (by rw [uIcc_of_le (rrVStar_mem_Icc M).2]; exact (Q_continuousOn_Iic M).mono (fun _ hv => hv.2))
        have hσf : IntervalIntegrable (fun v => σp v * M.f v) volume (rrVStar M) 1 :=
          ((hσp_cont.mono (Icc_subset_Icc_left (rrVStar_pos M).le)).mul
            (M.hf_cont.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1))).intervalIntegrable_of_Icc (rrVStar_mem_Icc M).2
        exact hQd.sub hσf
      have hi2 : IntervalIntegrable (fun v => (-M.f v / (M.m : ℝ)) * σp v + Q M v * dσp v) volume (rrVStar M) 1 := by
        have hQd : IntervalIntegrable (fun v => Q M v * dσp v) volume (rrVStar M) 1 :=
          (hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]
                                 exact Icc_subset_Icc_left (rrVStar_pos M).le)).continuousOn_mul
            (by rw [uIcc_of_le (rrVStar_mem_Icc M).2]; exact (Q_continuousOn_Iic M).mono (fun _ hv => hv.2))
        have hσf : IntervalIntegrable (fun v => (-M.f v / (M.m : ℝ)) * σp v) volume (rrVStar M) 1 :=
          (((M.hf_cont.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1)).neg.div_const _).mul
            (hσp_cont.mono (Icc_subset_Icc_left (rrVStar_pos M).le))).intervalIntegrable_of_Icc (rrVStar_mem_Icc M).2
        exact hσf.add hQd
      have hle_pt : ∫ v in (rrVStar M)..1, (Q M v * dσp v - σp v * M.f v) ≤
          ∫ v in (rrVStar M)..1, ((-M.f v / (M.m : ℝ)) * σp v + Q M v * dσp v) := by
        refine intervalIntegral.integral_mono_on (rrVStar_mem_Icc M).2 hi1 hi2 (fun v hv => ?_)
        have hσp_nn : 0 ≤ σp v := le_max_right _ _
        have hf_nn : 0 ≤ M.f v := M.f_nonneg_Iic hv.2
        have hm_ge2 : (2 : ℝ) ≤ M.m := by exact_mod_cast M.hm
        have h1m : 1 / (M.m : ℝ) ≤ 1 := (div_le_one M.m_pos_real).mpr (by linarith)
        have hdiff : ((-M.f v / (M.m : ℝ)) * σp v + Q M v * dσp v) - (Q M v * dσp v - σp v * M.f v) =
            (1 - 1 / (M.m : ℝ)) * (σp v * M.f v) := by ring
        linarith [mul_nonneg (sub_nonneg.mpr h1m) (mul_nonneg hσp_nn hf_nn)]
      dsimp only [Pi.neg_apply, Pi.div_apply] at hibp_Q
      linarith
    -- Below `rrVStar M`: `≤ Q(v*) * σp(v*)`
    have hbelow : ∫ v in M.a..(rrVStar M), (v * dσp v - σp v) * M.f v ≤ Q M (rrVStar M) * σp (rrVStar M) := by
      rcases eq_or_lt_of_le (rrVStar_mem_Icc M).1 with heq | hlt
      · rw [heq, intervalIntegral.integral_same]
        exact mul_nonneg (Q_nonneg M (rrVStar_mem_Icc M).2) (le_max_right _ _)
      · let φ : ℝ → ℝ := fun v => v * M.f v + M.F v
        have hφ_cont : ContinuousOn φ (Icc M.a (rrVStar M)) :=
          (continuousOn_id.mul (M.hf_cont.mono (Icc_subset_Icc_right (rrVStar_mem_Icc M).2))).add
            (M.F_continuousOn.mono (Icc_subset_Icc_right (rrVStar_mem_Icc M).2))
        have hφ_mono : MonotoneOn φ (Icc M.a (rrVStar M)) := hP3
        have hφ_nn : 0 ≤ φ M.a := by
          dsimp only [φ]; rw [M.hF_a, add_zero]
          exact mul_nonneg M.ha0 (M.f_nonneg_Iic M.ha1.le)
        have hdσp_av : IntervalIntegrable dσp volume M.a (rrVStar M) :=
          hdσp_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hlt.le]
                                exact Icc_subset_Icc M.ha0 (rrVStar_mem_Icc M).2)
        have hφ_ub := integral_mono_mul_deriv_le hlt.le hφ_cont hφ_mono hφ_nn
          (fun _ _ => le_max_right _ _) hdσp_av
          (fun x hx => hσp_eq M.a x ⟨M.ha0, M.ha1.le⟩ ⟨M.ha0.trans hx.1, hx.2.trans (rrVStar_mem_Icc M).2⟩)
        have hibp_F := vs_indef_integral_mul_sub hlt.le
          (M.f_intervalIntegrable M.ha1.le (rrVStar_mem_Icc M).2) hdσp_av
          (M.F_continuousOn.mono (Icc_subset_Icc_right (rrVStar_mem_Icc M).2))
          (hσp_cont.mono (Icc_subset_Icc M.ha0 (rrVStar_mem_Icc M).2))
          (fun x hx => (M.integral_f M.ha1.le (hx.2.trans (rrVStar_mem_Icc M).2)).symm)
          (fun x hx => hσp_eq M.a x ⟨M.ha0, M.ha1.le⟩ ⟨M.ha0.trans hx.1, hx.2.trans (rrVStar_mem_Icc M).2⟩)
        rw [M.hF_a, zero_mul, sub_zero] at hibp_F
        have hi_φd : IntervalIntegrable (fun v => φ v * dσp v) volume M.a (rrVStar M) :=
          hdσp_av.continuousOn_mul (by rw [uIcc_of_le hlt.le]; exact hφ_cont)
        have hi_Fσ : IntervalIntegrable (fun v => M.f v * σp v + M.F v * dσp v) volume M.a (rrVStar M) :=
          (((M.hf_cont.mono (Icc_subset_Icc_right (rrVStar_mem_Icc M).2)).mul
            (hσp_cont.mono (Icc_subset_Icc M.ha0 (rrVStar_mem_Icc M).2))).intervalIntegrable_of_Icc hlt.le).add
            (hdσp_av.continuousOn_mul (by rw [uIcc_of_le hlt.le]; exact M.F_continuousOn.mono (Icc_subset_Icc_right (rrVStar_mem_Icc M).2)))
        have hrew : ∫ v in M.a..(rrVStar M), (v * dσp v - σp v) * M.f v =
            (∫ v in M.a..(rrVStar M), φ v * dσp v) - ∫ v in M.a..(rrVStar M), (M.f v * σp v + M.F v * dσp v) := by
          rw [← intervalIntegral.integral_sub hi_φd hi_Fσ]
          exact intervalIntegral.integral_congr (fun v _ => by dsimp only [φ]; ring)
        have hQv : rrVStar M * M.f (rrVStar M) = Q M (rrVStar M) := by
          have h1 := Q_sub_vf_eq_neg_f_psi M (rrVStar_mem_Icc M)
          rw [psi_rrVStar_eq_zero_of_a_lt_rrVStar M hlt, mul_zero] at h1
          linarith
        have hφ_ub' : ∫ v in M.a..(rrVStar M), φ v * dσp v ≤
            (rrVStar M * M.f (rrVStar M) + M.F (rrVStar M)) * σp (rrVStar M) := hφ_ub
        rw [hQv] at hφ_ub'
        linarith
    linarith
  -- Conclusion: combine Steps 1–4 and compare with on-path revenue!
  have hPhi_q_0v : IntervalIntegrable (fun v => Phi M v (q v)) volume 0 (rrVStar M) :=
    hPhi_q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_pos M).le]; exact Icc_subset_Icc_right (rrVStar_mem_Icc M).2)
  have hPhi_q_v1 : IntervalIntegrable (fun v => Phi M v (q v)) volume (rrVStar M) 1 :=
    hPhi_q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]; exact Icc_subset_Icc_left (rrVStar_pos M).le)
  have hPhi_Q_0v : IntervalIntegrable (fun v => Phi M v (Q M v)) volume 0 (rrVStar M) :=
    hPhi_Q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_pos M).le]; exact Icc_subset_Icc_right (rrVStar_mem_Icc M).2)
  have hPhi_Q_v1 : IntervalIntegrable (fun v => Phi M v (Q M v)) volume (rrVStar M) 1 :=
    hPhi_Q_int.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (rrVStar_mem_Icc M).2]; exact Icc_subset_Icc_left (rrVStar_pos M).le)
  have hadd_q := intervalIntegral.integral_add_adjacent_intervals hPhi_q_0v hPhi_q_v1
  have hadd_Q := intervalIntegral.integral_add_adjacent_intervals hPhi_Q_0v hPhi_Q_v1
  have hdiv_le : B.sellerRev / (M.n : ℝ) ≤ ∫ v in (0 : ℝ)..1, Phi M v (Q M v) := by linarith
  have honPath : rrSellerRev M (HStar M) (uniformVisit M) 0 / (M.n : ℝ) = ∫ v in (0 : ℝ)..1, Phi M v (Q M v) :=
    rrSellerRev_onPath_eq_Phi M (uniformVisit M) (fun v hv => effDist_uniformVisit M 0 hv.2)
  rw [← honPath] at hdiv_le
  exact (div_le_div_iff_of_pos_right M.n_pos_real).mp hdiv_le

/-- (P1)–(P3) hold if `ψ_m` is nondecreasing on `[a, 1]` (Lemma B.1). -/
lemma weak_of_monotone (hpsi : MonotoneOn M.psi (Icc M.a 1)) :
    MonotoneOn M.psi (Icc (rrVStar M) 1) ∧ (∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0) ∧
    MonotoneOn (fun v => v * M.f v + M.F v) (Icc M.a (rrVStar M)) := by
  refine ⟨hpsi.mono (Icc_subset_Icc_left (rrVStar_mem_Icc M).1),
    fun v hv => (psi_neg_of_lt_rrVStar M hpsi hv).le, ?_⟩
  rcases (rrVStar_mem_Icc M).1.eq_or_lt with h | h
  · intro u hu v hv _
    rw [← h] at hu hv
    rw [le_antisymm hu.2 hu.1, le_antisymm hv.2 hv.1]
  · exact mul_f_add_F_monotoneOn M hpsi h

/-- The main equilibrium theorem when `ψ_m` is nondecreasing on `[a, 1]`. -/
theorem thm_random_reserve_eq (hpsi : MonotoneOn M.psi (Icc M.a 1))
    (B : AnonymousBICMech M) (hSR : IsSR_BIC_RR M (HStar M) B) :
    B.sellerRev ≤ rrSellerRev M (HStar M) (uniformVisit M) 0 :=
  let ⟨h1, h2, h3⟩ := weak_of_monotone M hpsi
  thm_random_reserve_eq_weak M h1 h2 h3 B hSR

/-- On-path revenue invariance: for ANY on-path SR visit strategy `θ_sym`, `B.sellerRev` is at most
`rrSellerRev M (HStar M) θ_sym 0`. -/
theorem thm_random_reserve_eq_any_onPath (hP1 : MonotoneOn M.psi (Icc (rrVStar M) 1))
    (hP2 : ∀ v ∈ Ico M.a (rrVStar M), M.psi v ≤ 0)
    (hP3 : MonotoneOn (fun v => v * M.f v + M.F v) (Icc M.a (rrVStar M)))
    (θ_sym : VisitStrategy M) (hSR_sym : IsSR_RR_Sym M (HStar M) θ_sym)
    (B : AnonymousBICMech M) (hSR : IsSR_BIC_RR M (HStar M) B) :
    B.sellerRev ≤ rrSellerRev M (HStar M) θ_sym 0 := by
  have h1 := thm_random_reserve_eq_weak M hP1 hP2 hP3 B hSR
  have hF_sym := randomReserve_onPath_sym M (HStar_continuous M).continuousOn
    (fun v hv => HStar_pos M hv.1) θ_sym hSR_sym 0
  have heq1 := rrSellerRev_onPath_eq_Phi M (uniformVisit M) (fun v hv => effDist_uniformVisit M 0 hv.2)
  have heq2 := rrSellerRev_onPath_eq_Phi M θ_sym hF_sym
  have heq : rrSellerRev M (HStar M) (uniformVisit M) 0 = rrSellerRev M (HStar M) θ_sym 0 := by
    have : rrSellerRev M (HStar M) (uniformVisit M) 0 / (M.n : ℝ) =
        rrSellerRev M (HStar M) θ_sym 0 / (M.n : ℝ) := heq1.trans heq2.symm
    exact (div_left_inj₀ M.n_pos_real.ne').mp this
  linarith

end MainTheorem

/-! ### Part 4: Corollary 1 — Special Cases (`cor_random_reserve_special_cases`) -/

section CorollarySpecialCases

/-! #### Part (i): Covered Markets (`ψ_m ≥ 0`) -/

/-- **Corollary 1(i) (`cor_HStar_covered`)**: If `ψ_m ≥ 0` on `[a, 1]`, then:
1. `0 < a` and `v* = a`,
2. `H*(v) = (v / a)^((n - 1) / (m - 1)^2)` on `[0, a]`,
3. the mean reserve `∫_0^a (1 - H*(v)) dv` equals Virág's `ρ* = (n - 1) a / ((m - 1)^2 + n - 1)`,
4. for every visit strategy `θ` and seller `j`, `SPA(H*)` yields the exact same interim
   allocations, surpluses, payments on `[a, 1]`, and seller revenue as `SPA(ρ*)`. -/
theorem cor_HStar_covered (M : Market) (hcov : ∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) :
    0 < M.a ∧
    rrVStar M = M.a ∧
    (∀ v ∈ Icc (0 : ℝ) M.a, HStar M v = (v / M.a) ^ (((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2)) ∧
    (∫ v in (0 : ℝ)..M.a, (1 - HStar M v)) = M.rhoStar ∧
    (∀ (θ : VisitStrategy M) (j : Fin M.m),
      let hρ1 : M.rhoStar ≤ 1 := by
        rcases eq_or_lt_of_le M.ha0 with ha0 | hapos
        · exfalso
          have h1 := psi_zero_neg M ha0.symm
          have h2 : 0 ≤ M.psi 0 := hcov 0 ⟨ha0.ge, zero_le_one⟩
          linarith
        · exact (M.rhoStar_lt_a hapos).le.trans M.ha1.le
      (∀ v ∈ Icc M.a 1, rrAlloc M (HStar M) (effDist M θ j) v =
        alloc M (SPA M.rhoStar M.rhoStar_nonneg hρ1) (effDist M θ j) v) ∧
      (∀ v ∈ Icc M.a 1, rrSurplus M (HStar M) (effDist M θ j) v =
        surplus M (SPA M.rhoStar M.rhoStar_nonneg hρ1) (effDist M θ j) v) ∧
      rrSellerRev M (HStar M) θ j =
        sellerRev M (SPA M.rhoStar M.rhoStar_nonneg hρ1) θ j) := by
  have ha_pos : 0 < M.a := by
    rcases eq_or_lt_of_le M.ha0 with ha0 | hapos
    · exfalso
      have h1 := psi_zero_neg M ha0.symm
      have h2 : 0 ≤ M.psi 0 := hcov 0 ⟨ha0.ge, zero_le_one⟩
      linarith
    · exact hapos
  have hvs : rrVStar M = M.a := rrVStar_eq_a_of_psi_nonneg M hcov
  set c := ((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2
  have hc_pos : 0 < c := div_pos M.n_sub_one_pos_real (sq_pos_of_pos M.m_sub_one_pos_real)
  have hH_formula : ∀ v ∈ Icc (0 : ℝ) M.a, HStar M v = (v / M.a) ^ c := by
    intro v hv
    rcases eq_or_lt_of_le hv.1 with rfl | hv0
    · rw [HStar_zero, zero_div, Real.zero_rpow hc_pos.ne']
    · rw [HStar_eq_exp M hv0 (by rw [hvs]; exact hv.2), hvs]
      have hint : ∫ u in v..M.a, HRate M u = c * Real.log (M.a / v) := by
        have hcongr : ∫ u in v..M.a, HRate M u = ∫ u in v..M.a, c * u⁻¹ := by
          refine intervalIntegral.integral_congr_ae ?_
          have hne : ∀ᵐ u ∂volume, u ≠ M.a := by simp [ae_iff, measure_singleton]
          filter_upwards [hne] with u hu hmem
          rw [uIoc_of_le hv.2] at hmem
          rw [HRate_below_a M (lt_trans hv0 hmem.1) (lt_of_le_of_ne hmem.2 hu), div_eq_mul_inv]
        rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos hv0 ha_pos]
      rw [hint, Real.rpow_def_of_pos (div_pos hv0 ha_pos)]
      congr 1
      rw [Real.log_div ha_pos.ne' hv0.ne', Real.log_div hv0.ne' ha_pos.ne']
      ring
  have hmean : ∫ v in (0 : ℝ)..M.a, (1 - HStar M v) = M.rhoStar := by
    have hcongr : ∫ v in (0 : ℝ)..M.a, HStar M v = ∫ v in (0 : ℝ)..M.a, (M.a ^ c)⁻¹ * v ^ c := by
      refine intervalIntegral.integral_congr (fun v hv => ?_)
      rw [uIcc_of_le M.ha0] at hv
      rw [hH_formula v hv, Real.div_rpow hv.1 ha_pos.le, div_eq_inv_mul]
    have hpow_int : ∫ v in (0 : ℝ)..M.a, v ^ c = M.a ^ (c + 1) / (c + 1) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (ne_of_gt (by linarith)), sub_zero]
    have hH_int : ∫ v in (0 : ℝ)..M.a, HStar M v = M.a / (c + 1) := by
      rw [hcongr, intervalIntegral.integral_const_mul, hpow_int, Real.rpow_add ha_pos, Real.rpow_one]
      have ha_pow_ne : M.a ^ c ≠ 0 := (Real.rpow_pos_of_pos ha_pos c).ne'
      field_simp [ha_pow_ne]
    rw [intervalIntegral.integral_sub intervalIntegrable_const ((HStar_continuous M).continuousOn.intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hH_int]
    unfold Market.rhoStar
    have hm1_ne : (M.m : ℝ) - 1 ≠ 0 := M.m_sub_one_pos_real.ne'
    have hden1 : c + 1 ≠ 0 := by linarith
    have hden2 : ((M.m : ℝ) - 1) ^ 2 + ((M.n : ℝ) - 1) ≠ 0 := by
      have := sq_pos_of_pos M.m_sub_one_pos_real
      have := M.n_sub_one_pos_real
      linarith
    have hfrac : c + 1 = (((M.m : ℝ) - 1) ^ 2 + ((M.n : ℝ) - 1)) / ((M.m : ℝ) - 1) ^ 2 := by
      dsimp only [c]; field_simp [hm1_ne]; ring
    rw [hfrac]
    field_simp [hm1_ne, hden2]
    ring
  refine ⟨ha_pos, hvs, hH_formula, hmean, fun θ j => ?_⟩
  have hρa : M.rhoStar < M.a := M.rhoStar_lt_a ha_pos
  have hρ1 : M.rhoStar ≤ 1 := hρa.le.trans M.ha1.le
  have halloc_eq : ∀ v ∈ Icc M.a 1, rrAlloc M (HStar M) (effDist M θ j) v =
      alloc M (SPA M.rhoStar M.rhoStar_nonneg hρ1) (effDist M θ j) v := by
    intro v hv
    unfold rrAlloc
    rw [HStar_of_rrVStar_le M (by rw [hvs]; exact hv.1), one_mul, alloc_SPA,
      ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr (hρa.le.trans hv.1)))]
  have hsurp_eq : ∀ v ∈ Icc M.a 1, rrSurplus M (HStar M) (effDist M θ j) v =
      surplus M (SPA M.rhoStar M.rhoStar_nonneg hρ1) (effDist M θ j) v := by
    intro v hv
    have hv0 : 0 ≤ v := M.ha0.trans hv.1
    rw [surplus_SPA_eq M M.rhoStar M.rhoStar_nonneg hρ1 (effDist M θ j)
      (vs_effDist_monotoneOn θ j) (fun x hx => effDist_nonneg θ j hx) hv0 hv.2,
      max_eq_left (hρa.le.trans hv.1)]
    have hrr_split : rrSurplus M (HStar M) (effDist M θ j) v =
        (∫ u in (0 : ℝ)..M.a, rrAlloc M (HStar M) (effDist M θ j) u) +
        ∫ u in M.a..v, rrAlloc M (HStar M) (effDist M θ j) u := by
      unfold rrSurplus
      have hc := rrAlloc_continuousOn M (HStar_continuous M).continuousOn
        ((effDist_continuousOn θ j).mono Icc_subset_Iic_self)
      have hint := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le M.ha0]; exact Icc_subset_Icc_right M.ha1.le))
        (hint.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hv.1]; exact Icc_subset_Icc M.ha0 hv.2))).symm
    have hspa_split : ∫ u in M.rhoStar..v, (effDist M θ j u) ^ (M.n - 1) =
        (∫ u in M.rhoStar..M.a, (effDist M θ j u) ^ (M.n - 1)) +
        ∫ u in M.a..v, (effDist M θ j u) ^ (M.n - 1) := by
      have hc : ContinuousOn (fun u => (effDist M θ j u) ^ (M.n - 1)) (Icc 0 1) :=
        ((effDist_continuousOn θ j).mono Icc_subset_Iic_self).pow (M.n - 1)
      have hint := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hρa.le]; exact Icc_subset_Icc M.rhoStar_nonneg M.ha1.le))
        (hint.mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le hv.1]; exact Icc_subset_Icc M.ha0 hv.2))).symm
    rw [hrr_split, hspa_split]
    have hpart1 : ∫ u in (0 : ℝ)..M.a, rrAlloc M (HStar M) (effDist M θ j) u =
        ∫ u in M.rhoStar..M.a, (effDist M θ j u) ^ (M.n - 1) := by
      have h1 : ∫ u in (0 : ℝ)..M.a, rrAlloc M (HStar M) (effDist M θ j) u =
          (∫ u in (0 : ℝ)..M.a, HStar M u) * (effDist M θ j M.a) ^ (M.n - 1) := by
        rw [← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [uIcc_of_le M.ha0] at hu
        unfold rrAlloc; rw [effDist_const_below_a θ j hu.2]
      have h2 : ∫ u in M.rhoStar..M.a, (effDist M θ j u) ^ (M.n - 1) =
          (M.a - M.rhoStar) * (effDist M θ j M.a) ^ (M.n - 1) := by
        have hcongr : ∫ u in M.rhoStar..M.a, (effDist M θ j u) ^ (M.n - 1) =
            ∫ _u in M.rhoStar..M.a, (effDist M θ j M.a) ^ (M.n - 1) := by
          refine intervalIntegral.integral_congr (fun u hu => ?_)
          rw [uIcc_of_le hρa.le] at hu
          rw [effDist_const_below_a θ j hu.2]
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      have hH_val : ∫ u in (0 : ℝ)..M.a, HStar M u = M.a - M.rhoStar := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const ((HStar_continuous M).continuousOn.intervalIntegrable),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hmean
        linarith
      rw [h1, h2, hH_val]
    have hpart2 : ∫ u in M.a..v, rrAlloc M (HStar M) (effDist M θ j) u =
        ∫ u in M.a..v, (effDist M θ j u) ^ (M.n - 1) := by
      refine intervalIntegral.integral_congr (fun u hu => ?_)
      rw [uIcc_of_le hv.1] at hu
      unfold rrAlloc; rw [HStar_of_rrVStar_le M (by rw [hvs]; exact hu.1), one_mul]
    rw [hpart1, hpart2]
  refine ⟨halloc_eq, hsurp_eq, ?_⟩
  unfold rrSellerRev sellerRev
  congr 1
  refine intervalIntegral.integral_congr (fun v hv => ?_)
  rw [uIcc_of_le M.ha1.le] at hv
  unfold rrPayment payment
  rw [halloc_eq v hv, hsurp_eq v hv]

/-! #### Part (ii): Uniform `[0, 1]` Closed Form -/

/-- The Uniform`[0, 1]` market with `m ≥ 2` sellers and `n ≥ 2` buyers. -/
noncomputable def uniformMarket (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) : Market where
  m := m
  n := n
  hm := hm
  hn := hn
  a := 0
  ha0 := le_rfl
  ha1 := zero_lt_one
  F := fun v => if v ≤ 0 then 0 else v
  f := fun v => if v < 0 then 0 else 1
  hF_a := by simp
  hF_1 := by simp
  hF_below := fun v hv => by simp [hv]
  hf_below := fun v hv => by simp [hv]
  hf_cont := (continuousOn_const (c := (1 : ℝ))).congr (fun v hv => by simp [not_lt.mpr hv.1])
  hf_pos := fun v hv => by simp [not_lt.mpr hv.1]
  hF_deriv_within := fun v hv => by
    have h1 : HasDerivWithinAt (fun x : ℝ => x) (1 : ℝ) (Icc 0 1) v := (hasDerivAt_id v).hasDerivWithinAt
    have hf1 : (if v < 0 then (0 : ℝ) else 1) = 1 := by simp [not_lt.mpr hv.1]
    change HasDerivWithinAt (fun x : ℝ => if x ≤ 0 then 0 else x) (if v < 0 then (0 : ℝ) else 1) (Icc 0 1) v
    rw [hf1]
    refine h1.congr (fun u hu => ?_) ?_
    · rcases eq_or_lt_of_le hu.1 with rfl | hpos
      · simp
      · simp [not_le.mpr hpos]
    · rcases eq_or_lt_of_le hv.1 with rfl | hpos
      · simp
      · simp [not_le.mpr hpos]
  hF_deriv_open := fun v hv => by
    have hf1 : (if v < 0 then (0 : ℝ) else 1) = 1 := by simp [not_lt.mpr hv.1.le]
    rw [hf1]
    refine (hasDerivAt_id v).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hv.1] with u hu
    rw [mem_Ioi] at hu
    simp [not_le.mpr hu]

/-- **Corollary 1(ii) (`cor_HStar_uniform`)**: For `F = Uniform[0, 1]`,
`v* = 1 / (m + 1)` and on `[0, 1 / (m + 1)]`,
`H*(v) = [(m + 1) v (m^2 / ((m + 1)(m - 1 + v)))^(m^2)]^((n - 1) / (m - 1)^2)`. -/
theorem cor_HStar_uniform (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let M := uniformMarket m n hm hn
    rrVStar M = 1 / ((m : ℝ) + 1) ∧
    ∀ v ∈ Icc (0 : ℝ) (1 / ((m : ℝ) + 1)),
      HStar M v =
        (((m : ℝ) + 1) * v *
          ((m : ℝ) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) - 1 + v))) ^ (m ^ 2)) ^
          (((n : ℝ) - 1) / ((m : ℝ) - 1) ^ 2) := by
  intro M
  have hMm : M.m = m := by dsimp only [M, uniformMarket]
  have hMn : M.n = n := by dsimp only [M, uniformMarket]
  have hMa : M.a = 0 := by dsimp only [M, uniformMarket]
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hpsi_eq : ∀ v ∈ Icc (0 : ℝ) 1, M.psi v = (((m : ℝ) + 1) * v - 1) / (m : ℝ) := by
    intro v hv
    unfold Market.psi
    have hFv : M.F v = v := by
      change (if v ≤ 0 then (0 : ℝ) else v) = v
      rcases eq_or_lt_of_le hv.1 with rfl | hpos
      · simp
      · simp [not_le.mpr hpos]
    have hfv : M.f v = 1 := by
      change (if v < 0 then (0 : ℝ) else 1) = 1
      simp [not_lt.mpr hv.1]
    rw [hFv, hfv, hMm]
    field_simp [hm_pos.ne']; ring
  have hvs : rrVStar M = 1 / ((m : ℝ) + 1) := by
    have hmem : (1 / ((m : ℝ) + 1)) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg zero_le_one hmp1_pos.le, (div_le_one hmp1_pos).mpr (by linarith)⟩
    have hpsi_vs : M.psi (1 / ((m : ℝ) + 1)) = 0 := by
      rw [hpsi_eq _ hmem]; field_simp [hmp1_pos.ne', hm_pos.ne']; ring
    refine le_antisymm ?_ ?_
    · refine rrVStar_le M (by rwa [hMa]) fun w hw => ?_
      rw [hpsi_eq w ⟨hmem.1.trans hw.1, hw.2⟩]
      refine div_nonneg ?_ hm_pos.le
      have := (div_le_iff₀ hmp1_pos).mp hw.1
      linarith
    · refine le_csInf (rrVStar_set_nonempty M) (fun v hv => ?_)
      have hv01 : v ∈ Icc (0 : ℝ) 1 := by simpa [hMa] using hv.1
      have h1 := hv.2 v ⟨le_rfl, hv.1.2⟩
      rw [hpsi_eq v hv01] at h1
      have h2 : 0 ≤ ((m : ℝ) + 1) * v - 1 := by
        have := mul_nonneg h1 hm_pos.le
        rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
      rw [div_le_iff₀ hmp1_pos]; linarith
  refine ⟨hvs, fun v hv => ?_⟩
  set c := ((n : ℝ) - 1) / ((m : ℝ) - 1) ^ 2
  have hc_pos : 0 < c := div_pos hn1_pos (sq_pos_of_pos hm1_pos)
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · rw [HStar_zero, mul_zero, zero_mul, Real.zero_rpow hc_pos.ne']
  · rw [HStar_eq_exp M hv0 (by rw [hvs]; exact hv.2), hvs]
    -- Partial fractions on `[v, 1/(m+1)]`: `HStarRate u = c * (1/u - m^2 / (m - 1 + u))`
    have hrate : ∀ u ∈ Icc v (1 / ((m : ℝ) + 1)),
        HStarRate M u = c * (u⁻¹ - (m : ℝ) ^ 2 * ((m : ℝ) - 1 + u)⁻¹) := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hv0 hu.1
      have hFu : M.F u = u := by change (if u ≤ 0 then (0 : ℝ) else u) = u; simp [not_le.mpr hu0]
      have hfu : M.f u = 1 := by change (if u < 0 then (0 : ℝ) else 1) = 1; simp [not_lt.mpr hu0.le]
      have hQu : Q M u = (1 - u) / (m : ℝ) := by unfold Q; rw [hFu, hMm]
      have hAu : M.A u = ((m : ℝ) - 1 + u) / (m : ℝ) := by
        rw [A_eq_one_sub_Q, hQu]; field_simp [hm_pos.ne']; ring
      unfold HStarRate
      rw [hQu, hAu, hfu, hMm, hMn]
      have hden_u : (m : ℝ) - 1 + u ≠ 0 := by linarith
      dsimp only [c]
      field_simp [hm_pos.ne', hm1_pos.ne', hu0.ne', hden_u]
      ring
    -- Antiderivative of `u⁻¹ - m^2 * (m - 1 + u)⁻¹` is `log u - m^2 * log (m - 1 + u)`
    let L : ℝ → ℝ := fun u => Real.log u - (m : ℝ) ^ 2 * Real.log ((m : ℝ) - 1 + u)
    have hL_deriv : ∀ u ∈ Icc v (1 / ((m : ℝ) + 1)),
        HasDerivAt L (u⁻¹ - (m : ℝ) ^ 2 * ((m : ℝ) - 1 + u)⁻¹) u := by
      intro u hu
      have hu0 : 0 < u := lt_of_lt_of_le hv0 hu.1
      have hden : (m : ℝ) - 1 + u ≠ 0 := by linarith
      have hd1 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu0.ne'
      have hd2 : HasDerivAt (fun x => Real.log ((m : ℝ) - 1 + x)) (((m : ℝ) - 1 + u)⁻¹) u := by
        have hlin : HasDerivAt (fun x : ℝ => (m : ℝ) - 1 + x) 1 u := by
          simpa [Pi.add_def] using (hasDerivAt_const u ((m : ℝ) - 1)).add (hasDerivAt_id u)
        simpa [div_eq_mul_inv] using hlin.log hden
      exact hd1.sub (hd2.const_mul ((m : ℝ) ^ 2))
    have hint_L : ∫ u in v..(1 / ((m : ℝ) + 1)), HRate M u = c * (L (1 / ((m : ℝ) + 1)) - L v) := by
      have hneg : ∀ u ∈ Ico M.a (rrVStar M), M.psi u ≤ 0 := fun u hu => by
        rw [hMa, hvs] at hu
        rw [hpsi_eq u ⟨hu.1, hu.2.le.trans ((div_le_one hmp1_pos).mpr (by linarith))⟩]
        refine div_nonpos_of_nonpos_of_nonneg ?_ hm_pos.le
        have := (lt_div_iff₀ hmp1_pos).mp hu.2
        linarith
      have hcongr : ∫ u in v..(1 / ((m : ℝ) + 1)), HRate M u =
          c * ∫ u in v..(1 / ((m : ℝ) + 1)), (u⁻¹ - (m : ℝ) ^ 2 * ((m : ℝ) - 1 + u)⁻¹) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ u ∂volume, u ≠ 1 / ((m : ℝ) + 1) := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with u hu1 hu
        rw [uIoc_of_le hv.2] at hu
        rw [HRate_eq M hneg (hv0.trans hu.1) (by rw [hvs]; exact lt_of_le_of_ne hu.2 hu1)]
        exact hrate u ⟨hu.1.le, hu.2⟩
      rw [hcongr]
      congr 1
      have hc_int : ContinuousOn (fun u => u⁻¹ - (m : ℝ) ^ 2 * ((m : ℝ) - 1 + u)⁻¹) (Icc v (1 / ((m : ℝ) + 1))) := by
        refine (continuousOn_id.inv₀ (fun u (hu : u ∈ Icc v (1 / ((m : ℝ) + 1))) =>
          (lt_of_lt_of_le hv0 hu.1).ne')).sub ?_
        refine continuousOn_const.mul ?_
        have hadd_c : ContinuousOn (fun u : ℝ => (m : ℝ) - 1 + u) (Icc v (1 / ((m : ℝ) + 1))) :=
          (continuous_const.add continuous_id).continuousOn
        exact hadd_c.inv₀ (fun u hu => by linarith [lt_of_lt_of_le hv0 hu.1])
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu => hL_deriv u (by rw [uIcc_of_le hv.2] at hu; exact hu))
        (hc_int.intervalIntegrable_of_Icc hv.2)
    rw [hint_L]
    have hbase_pos : 0 < ((m : ℝ) + 1) * v *
        ((m : ℝ) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) - 1 + v))) ^ (m ^ 2) := by
      refine mul_pos (mul_pos hmp1_pos hv0) (pow_pos (div_pos (sq_pos_of_pos hm_pos) (mul_pos hmp1_pos (by linarith))) _)
    rw [Real.rpow_def_of_pos hbase_pos]
    congr 1
    have h1 : (m : ℝ) - 1 + 1 / ((m : ℝ) + 1) = (m : ℝ) ^ 2 / ((m : ℝ) + 1) := by
      field_simp [hmp1_pos.ne']; ring
    have hlog_base : Real.log (((m : ℝ) + 1) * v *
        ((m : ℝ) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) - 1 + v))) ^ (m ^ 2)) = -(L (1 / ((m : ℝ) + 1)) - L v) := by
      have hden_v : 0 < (m : ℝ) - 1 + v := by linarith
      have hfrac_pos : 0 < (m : ℝ) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) - 1 + v)) :=
        div_pos (sq_pos_of_pos hm_pos) (mul_pos hmp1_pos hden_v)
      rw [Real.log_mul (mul_pos hmp1_pos hv0).ne' (pow_pos hfrac_pos _).ne',
        Real.log_mul hmp1_pos.ne' hv0.ne', Real.log_pow,
        Real.log_div (sq_pos_of_pos hm_pos).ne' (mul_pos hmp1_pos hden_v).ne',
        Real.log_mul hmp1_pos.ne' hden_v.ne']
      dsimp only [L]
      rw [h1, Real.log_div one_ne_zero hmp1_pos.ne', Real.log_one, zero_sub,
        Real.log_div (sq_pos_of_pos hm_pos).ne' hmp1_pos.ne']
      push_cast; ring
    rw [hlog_base]; ring

/-- **Corollary 1(ii) at `m = n = 2` (`cor_HStar_uniform_m2n2`)**:
For `Uniform[0, 1]` with `m = 2` sellers and `n = 2` buyers, `v* = 1/3` and
`H*(v) = (256 / 27) * (v / (1 + v)^4)` on `[0, 1/3]`. -/
theorem cor_HStar_uniform_m2n2 :
    let M := uniformMarket 2 2 le_rfl le_rfl
    rrVStar M = 1 / 3 ∧
    ∀ v ∈ Icc (0 : ℝ) (1 / 3), HStar M v = (256 / 27) * (v / (1 + v) ^ 4) := by
  have h := cor_HStar_uniform 2 2 le_rfl le_rfl
  dsimp only at h ⊢
  have hvs : rrVStar (uniformMarket 2 2 le_rfl le_rfl) = 1 / 3 := by
    rw [h.1]; norm_num
  refine ⟨hvs, fun v hv => ?_⟩
  have hv' : v ∈ Icc (0 : ℝ) (1 / ((2 : ℝ) + 1)) := by
    convert hv using 2; norm_num
  have h1 := h.2 v hv'
  have hexp : (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 1) ^ 2 = 1 := by norm_num
  rw [h1, hexp, Real.rpow_one]
  have hden : (1 : ℝ) + v ≠ 0 := by linarith [hv.1]
  norm_num
  field_simp [hden]
  ring

/-! #### Part (iii): Factorization `H* = H_1^(n-1)` and Limit Laws -/

/-- `n`-independent log-derivative rate, i.e. the positive part of `(Q(v) - v f(v)) / ((m - 1) v A(v))`. -/
noncomputable def H1Rate (M : Market) (v : ℝ) : ℝ :=
  max ((Q M v - v * M.f v) / (((M.m : ℝ) - 1) * v * M.A v)) 0

/-- `n`-independent base CDF `H_1(v)` such that `H*(v) = H_1(v)^(n - 1)`. -/
noncomputable def H1 (M : Market) (v : ℝ) : ℝ :=
  if v ≤ 0 then 0
  else if rrVStar M ≤ v then 1
  else Real.exp (-(∫ u in v..(rrVStar M), H1Rate M u))

lemma HRate_eq_mul_H1Rate (M : Market) (v : ℝ) :
    HRate M v = ((M.n : ℝ) - 1) * H1Rate M v := by
  unfold HRate HStarRate H1Rate
  rw [mul_max_of_nonneg _ _ M.n_sub_one_pos_real.le, mul_zero]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma HStar_eq_H1_pow (M : Market) (v : ℝ) :
    HStar M v = (H1 M v) ^ (M.n - 1) := by
  have hn1_ne : M.n - 1 ≠ 0 := by have := M.hn; omega
  have hcast : ((M.n - 1 : ℕ) : ℝ) = (M.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := M.hn; omega : 1 ≤ M.n), Nat.cast_one]
  by_cases hv0 : v ≤ 0
  · simp [HStar, H1, hv0, zero_pow hn1_ne]
  · by_cases hvs : rrVStar M ≤ v
    · simp [HStar, H1, hv0, hvs]
    · simp only [HStar, H1, hv0, hvs, ↓reduceIte]
      rw [← Real.exp_nat_mul]
      congr 1
      have hcongr : ∫ u in v..(rrVStar M), HRate M u =
          ((M.n : ℝ) - 1) * ∫ u in v..(rrVStar M), H1Rate M u := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun u _ => HRate_eq_mul_H1Rate M u)
      rw [hcongr, hcast]; ring

lemma H1_independent_of_n (M₁ M₂ : Market)
    (hm : M₁.m = M₂.m) (ha : M₁.a = M₂.a) (hF : M₁.F = M₂.F) (hf : M₁.f = M₂.f) :
    rrVStar M₁ = rrVStar M₂ ∧ H1 M₁ = H1 M₂ := by
  have hQ : Q M₁ = Q M₂ := by ext v; unfold Q; rw [hm, hF]
  have hA : M₁.A = M₂.A := by ext v; unfold Market.A; rw [hm, hF]
  have hpsi : M₁.psi = M₂.psi := by ext v; unfold Market.psi; rw [hm, hF, hf]
  have hvs : rrVStar M₁ = rrVStar M₂ := by unfold rrVStar; rw [ha, hpsi]
  have hrate : H1Rate M₁ = H1Rate M₂ := by ext v; unfold H1Rate; rw [hQ, hf, hm, hA]
  refine ⟨hvs, ?_⟩
  ext v; unfold H1; rw [hvs, hrate]

/-- **Corollary 1(iii) (`cor_HStar_factorization_and_limits`)**:
1. `H*(v) = H_1(v)^(n - 1)` for all `v`, where `H_1` is independent of `n`.
2. Fixed `m`, `n → ∞`: for every `ε > 0`, `H_1(v* - ε)^(n - 1) → 0` as `n → ∞`
   (the reserve converges in probability to `v*`).
3. `m, n → ∞` at `a = 0`: for any sequence of markets `Ms` on `[0, 1]` with fixed `(F₀, f₀)` and
   `Ms(k).m → ∞`, `rrVStar (Ms k) → 0` and for every `ε > 0`, `HStar (Ms k) ε = 1` eventually
   (the reserve converges in probability to cost `0`). -/
theorem cor_HStar_factorization_and_limits :
    (∀ (M : Market) (v : ℝ), HStar M v = (H1 M v) ^ (M.n - 1)) ∧
    (∀ (M₁ M₂ : Market), M₁.m = M₂.m → M₁.a = M₂.a → M₁.F = M₂.F → M₁.f = M₂.f →
      rrVStar M₁ = rrVStar M₂ ∧ H1 M₁ = H1 M₂) ∧
    (∀ (M : Market) (ε : ℝ), 0 < ε →
      Tendsto (fun n : ℕ => (H1 M (rrVStar M - ε)) ^ (n - 1)) atTop (𝓝 0)) ∧
    (∀ (Ms : ℕ → Market) (F₀ f₀ : ℝ → ℝ),
      (∀ k, (Ms k).a = 0) → (∀ k, (Ms k).F = F₀) → (∀ k, (Ms k).f = f₀) →
      Tendsto (fun k => ((Ms k).m : ℝ)) atTop atTop →
      Tendsto (fun k => rrVStar (Ms k)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ k in atTop, HStar (Ms k) ε = 1) := by
  refine ⟨HStar_eq_H1_pow, H1_independent_of_n, ?_, ?_⟩
  · -- Fixed `m`, `n → ∞`
    intro M ε hε
    have hlt1 : H1 M (rrVStar M - ε) < 1 := by
      have hH := HStar_lt_one M (show rrVStar M - ε < rrVStar M by linarith)
      rw [HStar_eq_H1_pow] at hH
      by_contra hge; push Not at hge
      have h1 : (1 : ℝ) ≤ (H1 M (rrVStar M - ε)) ^ (M.n - 1) := one_le_pow₀ hge
      linarith
    have hnn : 0 ≤ H1 M (rrVStar M - ε) := by
      unfold H1
      split_ifs
      · exact le_rfl
      · exact zero_le_one
      · exact (Real.exp_pos _).le
    have hpow : Tendsto (fun k : ℕ => (H1 M (rrVStar M - ε)) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt1
    exact hpow.comp (Filter.tendsto_sub_atTop_nat 1)
  · -- `m → ∞` at `a = 0`
    intro Ms F₀ f₀ ha0 hF0 hf0 hm_inf
    have hev_le : ∀ ε > 0, ∀ᶠ k in atTop, rrVStar (Ms k) ≤ ε := by
      intro ε hε
      by_cases hε1 : 1 ≤ ε
      · exact Filter.Eventually.of_forall (fun k => (rrVStar_mem_Icc (Ms k)).2.trans hε1)
      · push Not at hε1
        have hf_cont : ContinuousOn f₀ (Icc 0 1) := by
          have := (Ms 0).hf_cont
          rwa [ha0 0, hf0 0] at this
        have hf_pos : ∀ w ∈ Icc (0 : ℝ) 1, 0 < f₀ w := fun w hw => by
          have := (Ms 0).hf_pos w (by rwa [ha0 0])
          rwa [hf0 0] at this
        obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn
          (nonempty_Icc.mpr (zero_le_one (α := ℝ))) hf_cont
        have hc := hf_pos x hx
        have hbound : ∀ᶠ k in atTop, 1 / (ε * f₀ x) ≤ ((Ms k).m : ℝ) :=
          hm_inf.eventually (Filter.eventually_ge_atTop _)
        filter_upwards [hbound] with k hk
        refine rrVStar_le (Ms k) ⟨by rw [ha0 k]; exact hε.le, hε1.le⟩ fun w hw => ?_
        have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨hε.le.trans hw.1, hw.2⟩
        have hF_nn : 0 ≤ (Ms k).F w := ((Ms k).F_mem_Icc ⟨by rw [ha0 k]; exact hw01.1, hw.2⟩).1
        have hfw : f₀ x ≤ f₀ w := hmin hw01
        unfold Market.psi
        rw [hf0 k]
        have hden : 0 < ((Ms k).m : ℝ) * f₀ w := mul_pos (Ms k).m_pos_real (hf_pos w hw01)
        have hle : (1 - (Ms k).F w) / (((Ms k).m : ℝ) * f₀ w) ≤ ε := by
          rw [div_le_iff₀ hden]
          have h1 := (div_le_iff₀ (mul_pos hε hc)).mp hk
          have h2 : ((Ms k).m : ℝ) * (ε * f₀ x) ≤ ε * ((Ms k).m * f₀ w) := by
            have := mul_le_mul_of_nonneg_left hfw (mul_pos hε (Ms k).m_pos_real).le
            linarith
          linarith
        linarith [hw.1]
    constructor
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hev_le (ε / 2) (half_pos hε))
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (rrVStar_pos (Ms k))]
      linarith [hK k hk]
    · intro ε hε
      filter_upwards [hev_le ε hε] with k hk
      exact HStar_of_rrVStar_le (Ms k) hk

/-- **Bundled Corollary 1 (`cor_random_reserve_special_cases`)**:
Combines Parts (i) covered market, (ii) Uniform `[0, 1]` closed form & `m = n = 2`,
and (iii) factorization `H* = H_1^(n-1)` & limit laws. -/
theorem cor_random_reserve_special_cases :
    (∀ (M : Market), (∀ v ∈ Icc M.a 1, 0 ≤ M.psi v) →
      rrVStar M = M.a ∧
      (∀ v ∈ Icc (0 : ℝ) M.a, HStar M v = (v / M.a) ^ (((M.n : ℝ) - 1) / ((M.m : ℝ) - 1) ^ 2)) ∧
      (∫ v in (0 : ℝ)..M.a, (1 - HStar M v)) = M.rhoStar) ∧
    (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n),
      rrVStar (uniformMarket m n hm hn) = 1 / ((m : ℝ) + 1) ∧
      ∀ v ∈ Icc (0 : ℝ) (1 / ((m : ℝ) + 1)),
        HStar (uniformMarket m n hm hn) v =
          (((m : ℝ) + 1) * v *
            ((m : ℝ) ^ 2 / (((m : ℝ) + 1) * ((m : ℝ) - 1 + v))) ^ (m ^ 2)) ^
            (((n : ℝ) - 1) / ((m : ℝ) - 1) ^ 2)) ∧
    (rrVStar (uniformMarket 2 2 le_rfl le_rfl) = 1 / 3 ∧
      ∀ v ∈ Icc (0 : ℝ) (1 / 3), HStar (uniformMarket 2 2 le_rfl le_rfl) v = (256 / 27) * (v / (1 + v) ^ 4)) ∧
    (∀ (M : Market) (v : ℝ), HStar M v = (H1 M v) ^ (M.n - 1)) ∧
    (∀ (M : Market) (ε : ℝ), 0 < ε →
      Tendsto (fun n : ℕ => (H1 M (rrVStar M - ε)) ^ (n - 1)) atTop (𝓝 0)) := by
  refine ⟨fun M h => let ⟨_, h1, h2, h3, _⟩ := cor_HStar_covered M h; ⟨h1, h2, h3⟩,
    cor_HStar_uniform, cor_HStar_uniform_m2n2, HStar_eq_H1_pow,
    cor_HStar_factorization_and_limits.2.2.1⟩

end CorollarySpecialCases

end AuctionCompetition
