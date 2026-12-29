import AuctionCompetition.Defs
import AuctionCompetition.VisitStage
import AuctionCompetition.Cournot
import AuctionCompetition.CoveredMarkets
import AuctionCompetition.BindingReserves
import AuctionCompetition.Sharpness
import AuctionCompetition.Integration
import AuctionCompetition.FixedPointExistence
import AuctionCompetition.Remark1BIC
import AuctionCompetition.PaperGapsClosure
import AuctionCompetition.DuopolyAskingPrices
import AuctionCompetition.PureAskingFail
import AuctionCompetition.LargeMarketLimits
import AuctionCompetition.MixedEquilibrium
import AuctionCompetition.MixedLargeN

/-!
# Full Main-Paper Parity Bridge (`PaperParity.lean`)

Top-level unification theorems connecting all 15 library modules directly to the statements of
Mallesh M. Pai, *Auction Design under Competition* (`paper/auction-design-under-competition.tex`):

1. `thm_mcafee_limit_covered_anonymousBIC`: Connects **Theorem 7(iii)** (`thm:largen_res`, covered
   case `a > 0`) directly to `AnonymousBICMech` via `Remark1BIC.end_to_end_remark1_bic`, proving
   exact equilibrium against arbitrary anonymous BIC single-unit mechanisms under every SR
   continuation for all `m ≥ max 2 (max (mCurv SM) (mCov SM))` and `n ≥ 2`.
2. `thm_mixed_exist_and_largen`: Connects **Theorem 6** (`thm_mixed_exist`) directly to
   **Theorem 7(ii)** (`thm_mixed_largen`), verifying that the symmetric mixed asking-price
   equilibria whose existence is guaranteed by Theorem 6 satisfy `IsSymMixedAPEq` and obey the
   full large-`n` convergence and persistent-bottom-support bounds of Theorem 7(ii).
3. `prop_sz_singleton_instances`: Verifies **Proposition 6(iii)** (`prop:sz_exist`, Part (iii))
   explicitly on all three uniqueness classes cited in the paper:
   (a) arbitrary standard-auction profiles (Proposition 1),
   (b) arbitrary unilateral deviations from `SPA(ρ)^m` (Proposition 2), and
   (c) arbitrary duopoly asking-price profiles (Theorem 6(i) / Lemma D.2).
-/

open MeasureTheory Set Filter Topology

namespace AuctionCompetition

/-! ### 1. Theorem 7(iii) Covered Markets — Literal `AnonymousBICMech` Immunity -/

/-- **Theorem 7(iii) Covered Markets (`AnonymousBICMech` Bridge)**:
Under Assumption 2 (`SM : SmoothMarket`) with `0 < SM.a`, for every `m ≥ max 2 (max (mCurv SM) (mCov SM))`
and every `n ≥ 2`, `SPA(ρ*)^m` is an exact equilibrium against EVERY arbitrary anonymous BIC
single-unit mechanism `B : AnonymousBICMech M'` under EVERY SR continuation, with
`m_k * ρ*(m_k, n_k) → λ * a` and `ρ*(m_k, n_k) → 0` along `m_k, n_k → ∞, n_k / m_k → λ > 0`. -/
theorem thm_mcafee_limit_covered_anonymousBIC (SM : SmoothMarket) (P : SM.toMarket.InverseDemand)
    (ha : 0 < SM.a) :
    (∀ (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n),
      mCurv SM ≤ m → mCov SM ≤ m →
      let M' := (SM.withMN m n hm hn).toMarket
      ∀ (B : AnonymousBICMech M'),
        B.IsSR_BIC M'.rhoStar M'.rhoStar_nonneg (int_rhoStar_lt_one M').le →
        B.sellerRev ≤
          sellerRev M' (SPA M'.rhoStar M'.rhoStar_nonneg (int_rhoStar_lt_one M').le) (uniformVisit M') 0) ∧
    (∀ {m n : ℕ → ℕ} (hm2 : ∀ k, 2 ≤ m k) (hn2 : ∀ k, 2 ≤ n k) {lam : ℝ} (_hlam : 0 < lam),
      Tendsto (fun k => (m k : ℝ)) atTop atTop →
      Tendsto (fun k => (n k : ℝ) / (m k : ℝ)) atTop (𝓝 lam) →
      Tendsto (fun k => (m k : ℝ) * (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
        atTop (𝓝 (lam * SM.a)) ∧
      Tendsto (fun k => (SM.withMN (m k) (n k) (hm2 k) (hn2 k)).toMarket.rhoStar)
        atTop (𝓝 0)) := by
  refine ⟨fun m n hm hn hmc hmv B hSR => ?_, (thm_mcafee_limit_covered SM P ha).2⟩
  let M' := (SM.withMN m n hm hn).toMarket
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
  exact end_to_end_remark1_bic M' ha hpsi_mono hpsi_a B hSR

/-! ### 2. Theorem 6 + Theorem 7(ii) End-to-End Existence and Large-`n` Convergence -/

/-- **Theorem 6 + Theorem 7(ii) Combined**:
For any duopoly market (`M.m = 2`), for every `n ≥ 2` there EXISTS a symmetric mixed asking-price
equilibrium `σ_n` (`IsSymMixedAPEq (M.br_atN n) hm (σ_n)`), and EVERY sequence of such equilibria
satisfies `mixedAPRev → 1`, `mixedAPBS → 0`, `mixedAPWelfare → 2`, and (when `M.a = 0`) the
persistent bottom-support bound `σ_n {p | ε₀ < p.β} ≥ c' * A(ε₂)^n > 0`. -/
theorem thm_mixed_exist_and_largen (M : Market) (hm : M.m = 2) :
    (∀ n : ℕ, 2 ≤ n → ∃ σ : ProbabilityMeasure APParam, IsSymMixedAPEq (M.br_atN n) hm σ) ∧
    (∀ σ : ℕ → ProbabilityMeasure APParam,
      (∀ n : ℕ, 2 ≤ n → IsSymMixedAPEq (M.br_atN n) hm (σ n)) →
      Tendsto (fun n => mixedAPRev (M.br_atN n) hm (σ n)) atTop (𝓝 1) ∧
      Tendsto (fun n => mixedAPBS (M.br_atN n) hm (σ n)) atTop (𝓝 0) ∧
      Tendsto (fun n => mixedAPWelfare (M.br_atN n) hm (σ n)) atTop (𝓝 2)) ∧
    (M.a = 0 →
      (0 < v2Inf M ∧ v2Inf M < 1) ∧
      ∀ {ε₀ ε₂ : ℝ}, 0 < ε₀ → ε₀ < ε₂ → ε₂ < v2Inf M →
        ∃ (c' : ℝ) (N₀ : ℕ), 0 < c' ∧ 2 ≤ N₀ ∧
          ∀ (n : ℕ), N₀ ≤ n →
            ∀ (σ : ProbabilityMeasure APParam), IsSymMixedAPEq (M.br_atN n) hm σ →
              ENNReal.ofReal (c' * (M.A ε₂) ^ n) ≤
                (σ : Measure APParam) {p : APParam | ε₀ < p.β} ∧
              0 < (σ : Measure APParam) {p : APParam | ε₀ < p.β}) := by
  refine ⟨fun n _ => ?_, fun σ hσ => thm_mixed_largen_convergence M hm σ hσ,
    fun ha0 => ⟨v2Inf_mem_Ioo M hm ha0, fun hε0 hε02 hε2 => ?_⟩⟩
  · obtain ⟨σ, hpure, _⟩ := thm_mixed_asking_price_eq_exists (M.br_atN n) hm
    exact ⟨σ, hpure⟩
  · obtain ⟨c', hc', N₀, hN₀, hbd⟩ := thm_mixed_largen_bottom_support M hm ha0 hε0 hε02 hε2
    exact ⟨c', N₀, hc', hN₀, fun n hn σ hσ => hbd n hn σ hσ⟩

/-! ### 3. Proposition 6(iii) Singleton Payoff Instances -/

/-- **Proposition 6(iii) Uniqueness Classes (`prop_sz_singleton_instances`)**:
At every `μ : Fin M.m → KPoolParam K` whose induced profile `kPoolProfile M μ` is:
(a) any standard-auction profile (`∀ j, (kPoolMech (μ j)).pools = []`), OR
(b) any unilateral deviation from `SPA(ρ)^m` (`ρ ∈ [0, 1)`, `∀ j ≠ 0, kPoolMech (μ j) = SPA ρ ...`), OR
(c) any duopoly asking-price pair (`M.m = 2`, `kPoolProfile M μ = duopolyAPProfile M hm p₁ p₂`),
all SR continuations induce a unique seller revenue vector `u`, so `srPayoffSet M K μ = {u}`,
`srPayoffConv M K μ = {u}`, and every sharing rule `q` with `q μ ∈ srPayoffConv M K μ` satisfies
`q μ = u` with no randomization. -/
theorem prop_sz_singleton_instances (M : Market) (K : ℕ) (μ : Fin M.m → KPoolParam K) :
    ((∀ j : Fin M.m, (kPoolMech (μ j)).pools = []) →
      ∃ u : Fin M.m → ℝ, srPayoffSet M K μ = {u} ∧ srPayoffConv M K μ = {u} ∧
        ∀ q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ), q μ ∈ srPayoffConv M K μ → q μ = u) ∧
    (∀ (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1),
      (∀ j : Fin M.m, j ≠ 0 → kPoolMech (μ j) = SPA ρ hρ0 hρ1.le) →
      ∃ u : Fin M.m → ℝ, srPayoffSet M K μ = {u} ∧ srPayoffConv M K μ = {u} ∧
        ∀ q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ), q μ ∈ srPayoffConv M K μ → q μ = u) ∧
    (∀ (hm : M.m = 2) (p₁ p₂ : APParam),
      (fun j => kPoolMech (μ j)) = duopolyAPProfile M hm p₁ p₂ →
      ∃ u : Fin M.m → ℝ, srPayoffSet M K μ = {u} ∧ srPayoffConv M K μ = {u} ∧
        ∀ q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ), q μ ∈ srPayoffConv M K μ → q μ = u) := by
  have hsingle : ∀ u : Fin M.m → ℝ,
      (∀ θ : VisitStrategy M, IsSR M (fun j => kPoolMech (μ j)) θ →
        (fun j => sellerRev M (kPoolMech (μ j)) θ j) = u) →
      srPayoffSet M K μ = {u} ∧ srPayoffConv M K μ = {u} ∧
        ∀ q : (Fin M.m → KPoolParam K) → (Fin M.m → ℝ), q μ ∈ srPayoffConv M K μ → q μ = u := by
    intro u hall
    obtain ⟨θ₀, hSR₀⟩ := prop2_sr_exists M (fun j => kPoolMech (μ j))
    have hset : srPayoffSet M K μ = {u} := by
      ext w
      simp only [srPayoffSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨θ, hSR, hw⟩
        funext j; rw [hw j]; exact congrFun (hall θ hSR) j
      · rintro rfl
        exact ⟨θ₀, hSR₀, fun j => (congrFun (hall θ₀ hSR₀) j).symm⟩
    exact ⟨hset, prop_sz_singleton M K μ hset⟩
  refine ⟨fun hspa => ?_, fun ρ hρ0 hρ1 hriv => ?_, fun hm p₁ p₂ hap => ?_⟩
  · -- (a) Arbitrary standard-auction profile (Proposition 1)
    let r : Fin M.m → ℝ := fun j => (kPoolMech (μ j)).r
    have hr0 : ∀ j, 0 ≤ r j := fun j => (kPoolMech (μ j)).hr0
    have hr1 : ∀ j, r j ≤ 1 := fun j => (kPoolMech (μ j)).hr1
    have hprof : (fun j => kPoolMech (μ j)) = fun j => SPA (r j) (hr0 j) (hr1 j) := by
      funext j
      cases hm_j : kPoolMech (μ j) with
      | mk rj hr0j hr1j pj hpj hdisj =>
        have hp_nil : pj = [] := by simpa [hm_j] using hspa j
        subst hp_nil
        simp [SPA, r, hm_j]
    obtain ⟨θ₀, hSR₀⟩ := prop2_sr_exists M (fun j => kPoolMech (μ j))
    refine ⟨fun j => sellerRev M (kPoolMech (μ j)) θ₀ j, hsingle _ fun θ hSR => ?_⟩
    funext j
    have h1 := prop1_payoff_unique (M := M) r hr0 hr1 (hprof ▸ hSR) (hprof ▸ hSR₀)
    have hj : kPoolMech (μ j) = SPA (r j) (hr0 j) (hr1 j) := congrFun hprof j
    rw [hj]; exact h1.2.2.2 j
  · -- (b) Unilateral deviation from `SPA(ρ)^m` (Proposition 2)
    have hprof : (fun j => kPoolMech (μ j)) = unilateralProfile M (kPoolMech (μ 0)) ρ hρ0 hρ1.le := by
      funext j
      unfold unilateralProfile
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, hriv j hj]
    obtain ⟨θ₀, hSR₀⟩ := prop2_sr_exists M (fun j => kPoolMech (μ j))
    refine ⟨fun j => sellerRev M (kPoolMech (μ j)) θ₀ j, hsingle _ fun θ hSR => ?_⟩
    funext j
    have h2 := prop2_payoff_unique (M := M) (kPoolMech (μ 0)) ρ hρ0 hρ1.le (hprof ▸ hSR) (hprof ▸ hSR₀)
    have hj : kPoolMech (μ j) = unilateralProfile M (kPoolMech (μ 0)) ρ hρ0 hρ1.le j := congrFun hprof j
    rw [hj]; exact h2.2.2.2 j
  · -- (c) Duopoly asking-price pair (Theorem 6(i) / Lemma D.2)
    obtain ⟨θ₀, hSR₀⟩ := prop2_sr_exists M (fun j => kPoolMech (μ j))
    refine ⟨fun j => sellerRev M (kPoolMech (μ j)) θ₀ j, hsingle _ fun θ hSR => ?_⟩
    funext j
    have h0 := apRev_eq_sellerRev M hm p₁ p₂ (hap ▸ hSR)
    have h0' := apRev_eq_sellerRev M hm p₁ p₂ (hap ▸ hSR₀)
    have hsw := apRev_eq_sellerRev M hm p₂ p₁ (isSR_swapVisit M hm p₁ p₂ (hap ▸ hSR))
    have hsw' := apRev_eq_sellerRev M hm p₂ p₁ (isSR_swapVisit M hm p₁ p₂ (hap ▸ hSR₀))
    rcases fin_eq_zero_or_rivalIdx M hm j with rfl | rfl
    · have hm0 : kPoolMech (μ 0) = apMech p₁ := by
        have := congrFun hap 0; simpa [duopolyAPProfile] using this
      rw [hm0]; exact h0.trans h0'.symm
    · have hm1 : kPoolMech (μ (rivalIdx M)) = apMech p₂ := by
        have := congrFun hap (rivalIdx M)
        simpa [duopolyAPProfile, rivalIdx_ne_zero M] using this
      have hrev_sw : ∀ θ' : VisitStrategy M,
          sellerRev M (apMech p₂) (swapVisit M hm θ') 0 = sellerRev M (apMech p₂) θ' (rivalIdx M) := fun θ' => by
        unfold sellerRev
        congr 1
      rw [hm1, ← hrev_sw θ, ← hrev_sw θ₀]; exact hsw.trans hsw'.symm

end AuctionCompetition
