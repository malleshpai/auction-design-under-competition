import CompetingLotteries.Positive

/-!
# Corollary 2, remaining parts, and Example 1

The closed form of `H*` for two sellers, two buyers and uniform values, and convergence in
probability of the reserve to `v*` as the number of buyers grows.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-- **Corollary 2(i), `m = n = 2`.** For values uniform on `[0, 1]`, `v* = 1/3` and
`H*(v) = (256/27) v / (1+v)⁴` on `[0, 1/3]`. -/
theorem corollary2_uniform_two_two :
    let M := uniformMarket 2 2 le_rfl le_rfl
    rrVStar M = 1 / 3 ∧
    ∀ v ∈ Icc (0 : ℝ) (1 / 3), HStar M v = (256 / 27) * (v / (1 + v) ^ 4) :=
  cor_HStar_uniform_m2n2

/-- `v*` does not depend on the number of buyers. -/
lemma rrVStar_br_atN (M : Market) (n : ℕ) : rrVStar (M.br_atN n) = rrVStar M :=
  (H1_independent_of_n (M.br_atN n) M rfl rfl rfl rfl).1

/-- **Corollary 2(ii).** Fix `m` and `F`. As the number of buyers grows, a reserve drawn from `H*`
converges in probability to `v*`. -/
theorem corollary2_many_buyers (M : Market) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => ((kStar (M.br_atN n) : ProbabilityMeasure (Icc (0 : ℝ) 1)) :
        Measure (Icc (0 : ℝ) 1)).real {r | ε ≤ |(r : ℝ) - rrVStar M|}) atTop (𝓝 0) := by
  have hlim := cor_HStar_factorization_and_limits.2.2.1 M ε hε
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  set κ := ((kStar (M.br_atN n)).toMeasure) with hκ
  have hle : ∀ v : ℝ, κ.real {r | (r : ℝ) ≤ v} = HStar (M.br_atN n) v :=
    fun v => resCDF_kStar (M.br_atN n) v
  have hset : MeasurableSet {r : Icc (0 : ℝ) 1 | (r : ℝ) ≤ rrVStar M} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hnull : κ.real {r | (r : ℝ) ≤ rrVStar M}ᶜ = 0 := by
    rw [probReal_compl_eq_one_sub hset, hle, ← rrVStar_br_atN M n, HStar_rrVStar, sub_self]
  have hpow : HStar (M.br_atN n) (rrVStar M - ε) = H1 M (rrVStar M - ε) ^ (n - 1) := by
    rw [HStar_eq_H1_pow, M.br_atN_n hn, (H1_independent_of_n (M.br_atN n) M rfl rfl rfl rfl).2]
  calc κ.real {r | ε ≤ |(r : ℝ) - rrVStar M|}
      ≤ κ.real ({r | (r : ℝ) ≤ rrVStar M - ε} ∪ {r | (r : ℝ) ≤ rrVStar M}ᶜ) := by
        refine measureReal_mono fun r hr => ?_
        by_cases h : (r : ℝ) ≤ rrVStar M
        · left
          have h' : ε ≤ |(r : ℝ) - rrVStar M| := hr
          rw [abs_of_nonpos (by linarith)] at h'
          change (r : ℝ) ≤ rrVStar M - ε
          linarith
        · right; exact h
    _ ≤ κ.real {r | (r : ℝ) ≤ rrVStar M - ε} + κ.real {r | (r : ℝ) ≤ rrVStar M}ᶜ :=
        measureReal_union_le _ _
    _ = H1 M (rrVStar M - ε) ^ (n - 1) := by rw [hle, hnull, add_zero, hpow]

/-- **Example 1.** In the truncated Pareto duopoly on `[1/2, 1]`, `SPA(ρ*)²` with
`ρ* = (n-1)/(2n)` is a robust equilibrium for every `n ≥ 2`, although `ψ₁` is positive everywhere
and strictly decreasing near the bottom. -/
theorem example1_pareto (n : ℕ) (hn : 2 ≤ n) :
    let M := (example1_pareto_market n hn).toMarket
    IsRobustEquilibrium M (rhoStarProfile M) ∧
    M.rhoStar = ((n : ℝ) - 1) / (2 * (n : ℝ)) ∧
    (∀ v ∈ Icc (1 / 2 : ℝ) 1, 0 < M.psi1 v) ∧
    StrictAntiOn M.psi1 (Icc (1 / 2 : ℝ) (1 / 2 + 91 / 1782)) := by
  intro M
  have h := example1_duopoly_cournot n hn
  dsimp only at h
  have ha : M.a = 1 / 2 := rfl
  refine ⟨theorem1_covered M (by rw [ha]; norm_num) ?_ ?_, h.2.2.2.1,
    (example1_psi1_min_pos n hn).2.2, example1_monopolist_irons n hn⟩
  · rw [ha]; exact h.1.monotoneOn
  · rw [ha]; exact h.2.2.1.le

end CompetingLotteries
