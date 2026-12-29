import CompetingLotteries.Equilibrium

/-!
# Proposition 2: no symmetric deterministic auction with a binding reserve is an equilibrium

For every reserve `ρ ∈ [a, 1]`, some deterministic deviation from `SPA(ρ)^m` raises the deviating
seller's revenue in every sequentially rational continuation. For `ρ ∈ (0, 1)` the deviation is an
asking price: the auction with reserve `ρ` that pools the bids in a short interval `(ρ, β)`.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

variable (M : Market)

lemma unifVisit_isSR (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsSR M (fun _ => SPA ρ hρ0 hρ1) (unifVisit M) := (prop1_symmetric M ρ hρ0 hρ1).1

/-- **Proposition 2, explicit deviation.** If `a ≤ ρ` and `0 < ρ < 1`, then every asking price
`(ρ, {(ρ, β)})` with `β` close enough to `ρ` raises the deviating seller's revenue in every
sequentially rational continuation. -/
theorem theorem2_asking_price {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hρa : M.a ≤ ρ) :
    ∀ᶠ β in 𝓝[>] ρ, ∃ (hρβ : ρ < β) (hβ1 : β ≤ 1),
      GainsAlways M ρ hρ0.le hρ1.le (askingMech ρ β hρ0.le hρβ hβ1) := by
  obtain ⟨β₀, hβ₀, eOfβ, hSR, _, _, _, hgain⟩ := theorem3_asking_price_gain M hρ0 hρ1 hρa
  filter_upwards [hgain, Ioo_mem_nhdsGT hβ₀.1] with β hβ hmem
  obtain ⟨hρβ, hβ1, hlt⟩ := hβ
  refine ⟨hρβ, hβ1, ?_⟩
  exact gainsAlways_of_gain (θb := unifVisit M) ((hSR β hmem).2.2 hβ1)
    (unifVisit_isSR M ρ hρ0.le hρ1.le) (sub_pos.mp hlt)

/-- At `ρ = 1` any lower reserve is a profitable deviation in every continuation. -/
theorem theorem2_rho_one {r₁ : ℝ} (hr0 : 0 ≤ r₁) (hr1 : r₁ < 1) :
    GainsAlways M 1 zero_le_one le_rfl (SPA r₁ hr0 hr1.le) := by
  obtain ⟨h0, hSR, hpos⟩ := theorem3_rho_one_fails_all_r1 M hr0 hr1
  exact gainsAlways_of_gain (θb := uniformVisit M) hSR
    (prop1_symmetric M 1 zero_le_one le_rfl).1 (by rw [h0]; exact hpos)

/-- At `a = ρ = 0` some positive reserve is a profitable deviation in every continuation. -/
theorem theorem2_rho_zero (ha : M.a = 0) :
    ∃ (r₁ : ℝ) (hr0 : 0 < r₁) (hr1 : r₁ < 1),
      GainsAlways M 0 le_rfl zero_le_one (SPA r₁ hr0.le hr1.le) := by
  obtain ⟨r₁, hr0, hr1, θ, hSR, hlt⟩ := theorem3_zero_reserve_fails M ha
  exact ⟨r₁, hr0, hr1, gainsAlways_of_gain (θb := unifVisit M) hSR
    (unifVisit_isSR M 0 le_rfl zero_le_one) hlt⟩

/-- For every reserve `ρ ∈ [a, 1]` some deterministic mechanism gains in every continuation. -/
theorem theorem2_exists_deviation (ρ : ℝ) (hρa : M.a ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ m1 : HierarchicalMech, GainsAlways M ρ (M.ha0.trans hρa) hρ1 m1 := by
  rcases hρ1.eq_or_lt with h1 | h1
  · subst h1; exact ⟨_, theorem2_rho_one M le_rfl zero_lt_one⟩
  · rcases (M.ha0.trans hρa).eq_or_lt with h0 | h0
    · subst h0
      obtain ⟨r₁, hr0, hr1, h⟩ := theorem2_rho_zero M (le_antisymm hρa M.ha0)
      exact ⟨_, h⟩
    · obtain ⟨β, hρβ, hβ1, h⟩ := (theorem2_asking_price M h0 h1 hρa).exists
      exact ⟨_, h⟩

/-- **Proposition 2.** For every `ρ ∈ [a, 1]`, `SPA(ρ)^m` is not an equilibrium. -/
theorem theorem2_not_equilibrium (ρ : ℝ) (hρa : M.a ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ IsEquilibrium M (spaProfile M ρ (M.ha0.trans hρa) hρ1) := by
  obtain ⟨m1, h⟩ := theorem2_exists_deviation M ρ hρa hρ1
  exact h.not_equilibrium

/-- If `a = 0`, no symmetric profile of second price auctions is an equilibrium. -/
theorem theorem2_a_zero (ha : M.a = 0) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ¬ IsEquilibrium M (spaProfile M ρ hρ0 hρ1) :=
  theorem2_not_equilibrium M ρ (ha.le.trans hρ0) hρ1

end CompetingLotteries
