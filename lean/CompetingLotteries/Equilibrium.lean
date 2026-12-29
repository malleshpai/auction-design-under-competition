import CompetingLotteries.Existence

/-!
# The game between sellers and its equilibria

Each seller chooses a lottery over hierarchical mechanisms. A *continuation rule* selects a
sequentially rational visit strategy after every profile of lotteries. A profile is an
*equilibrium* if some continuation rule makes every unilateral deviation unprofitable, and a
*robust equilibrium* if every continuation rule does.

The file also contains the relabelling of sellers, which lets one check deviations by a single
seller when the profile is symmetric, and two criteria used later: one for robust equilibria and
one for profiles that are not equilibria.
-/

open MeasureTheory Set Filter Topology

namespace CompetingLotteries

open AuctionCompetition

/-- A profile of strategies: one lottery over hierarchical mechanisms per seller. -/
abbrev Profile (M : Market) := Fin M.m → Lottery

/-- A continuation rule selects a sequentially rational visit strategy after every profile. -/
structure ContinuationRule (M : Market) where
  visit : Profile M → VisitStrategy M
  sr : ∀ μs, IsSRL M μs (visit μs)

/-- Expected revenue of seller `j` after the profile `μs` when buyers follow the rule `σ`. -/
noncomputable def ContinuationRule.payoff {M : Market} (σ : ContinuationRule M) (μs : Profile M)
    (j : Fin M.m) : ℝ :=
  lSellerRev M (μs j) (σ.visit μs) j

/-- Under the rule `σ`, no seller gains from any unilateral deviation to any lottery. -/
def IsNashUnder {M : Market} (σ : ContinuationRule M) (μs : Profile M) : Prop :=
  ∀ (j : Fin M.m) (ν : Lottery), σ.payoff (Function.update μs j ν) j ≤ σ.payoff μs j

/-- `μs` is an equilibrium: some continuation rule makes all deviations unprofitable. -/
def IsEquilibrium (M : Market) (μs : Profile M) : Prop :=
  ∃ σ : ContinuationRule M, IsNashUnder σ μs

/-- `μs` is a robust equilibrium: every continuation rule makes all deviations unprofitable. -/
def IsRobustEquilibrium (M : Market) (μs : Profile M) : Prop :=
  ∀ σ : ContinuationRule M, IsNashUnder σ μs

/-- Continuation rules exist, by Proposition 1. -/
theorem exists_continuationRule (M : Market) : Nonempty (ContinuationRule M) := by
  choose f hf using prop1_sr_exists_lottery M
  exact ⟨⟨f, hf⟩⟩

theorem IsRobustEquilibrium.isEquilibrium {M : Market} {μs : Profile M}
    (h : IsRobustEquilibrium M μs) : IsEquilibrium M μs := by
  obtain ⟨σ⟩ := exists_continuationRule M
  exact ⟨σ, h σ⟩

/-! ### Relabelling sellers -/

/-- The visit strategy in which seller `j` is visited as seller `e j` was. -/
def relabel {M : Market} (θ : VisitStrategy M) (e : Equiv.Perm (Fin M.m)) : VisitStrategy M where
  θ := fun j => θ.θ (e j)
  hmeas := fun j => θ.hmeas (e j)
  hnonneg := fun j => θ.hnonneg (e j)
  hsum := fun v hv => by rw [← θ.hsum v hv]; exact Equiv.sum_comp e fun j => θ.θ j v

lemma effDist_relabel {M : Market} (θ : VisitStrategy M) (e : Equiv.Perm (Fin M.m))
    (j : Fin M.m) : effDist M (relabel θ e) j = effDist M θ (e j) := rfl

lemma lSellerRev_relabel {M : Market} (μ : Lottery) (θ : VisitStrategy M)
    (e : Equiv.Perm (Fin M.m)) (j : Fin M.m) :
    lSellerRev M μ (relabel θ e) j = lSellerRev M μ θ (e j) := rfl

lemma isSRL_relabel {M : Market} {μs : Profile M} {θ : VisitStrategy M} (h : IsSRL M μs θ)
    (e : Equiv.Perm (Fin M.m)) : IsSRL M (μs ∘ e) (relabel θ e) := by
  filter_upwards [h] with v hv j k hj
  exact hv (e j) (e k) hj

lemma update_const_comp_swap {M : Market} (μ ν : Lottery) (i j : Fin M.m) :
    (Function.update (fun _ : Fin M.m => μ) j ν) ∘ (Equiv.swap i j) =
      Function.update (fun _ : Fin M.m => μ) i ν := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · have h : Equiv.swap i j k ≠ j := by
      intro h
      have := congrArg (Equiv.swap i j) h
      rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
      exact hk this
    simp [Function.update_of_ne hk, Function.update_of_ne h]

/-! ### Two criteria for symmetric profiles -/

/-- If, whatever sequentially rational continuations are used on and off the path, a deviation of
seller `0` from the symmetric profile does not pay, then the profile is a robust equilibrium. -/
theorem robust_of_seller0 {M : Market} {μ : Lottery}
    (h : ∀ (ν : Lottery) (θ θ' : VisitStrategy M),
      IsSRL M (Function.update (fun _ => μ) (0 : Fin M.m) ν) θ → IsSRL M (fun _ => μ) θ' →
      lSellerRev M ν θ 0 ≤ lSellerRev M μ θ' 0) :
    IsRobustEquilibrium M (fun _ => μ) := by
  intro σ j ν
  unfold ContinuationRule.payoff
  rw [Function.update_self]
  have h1 := isSRL_relabel (σ.sr (Function.update (fun _ => μ) j ν)) (Equiv.swap 0 j)
  rw [update_const_comp_swap] at h1
  have h2 := isSRL_relabel (σ.sr (fun _ => μ)) (Equiv.swap 0 j)
  have h3 := h ν _ _ h1 h2
  rwa [lSellerRev_relabel, lSellerRev_relabel, Equiv.swap_apply_left] at h3

/-- If some deviation of some seller pays whatever sequentially rational continuations are used on
and off the path, then the profile is not an equilibrium. -/
theorem not_equilibrium_of_gain {M : Market} {μs : Profile M} (j : Fin M.m) (ν : Lottery)
    (h : ∀ θ θ' : VisitStrategy M, IsSRL M (Function.update μs j ν) θ → IsSRL M μs θ' →
      lSellerRev M (μs j) θ' j < lSellerRev M ν θ j) :
    ¬ IsEquilibrium M μs := by
  rintro ⟨σ, hσ⟩
  have h1 := hσ j ν
  unfold ContinuationRule.payoff at h1
  rw [Function.update_self] at h1
  exact absurd h1 (not_le.mpr (h _ _ (σ.sr _) (σ.sr _)))

/-! ### Deterministic profiles and deterministic deviations -/

lemma update_det {M : Market} (ms : Fin M.m → HierarchicalMech) (j : Fin M.m)
    (m : HierarchicalMech) :
    Function.update (fun k => det (ms k)) j (det m) = fun k => det (Function.update ms j m k) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp
  · simp [Function.update_of_ne hk]

lemma update_spa_eq_unilateral {M : Market} (m1 : HierarchicalMech) (ρ : ℝ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) :
    Function.update (fun _ : Fin M.m => SPA ρ hρ0 hρ1) 0 m1 = unilateralProfile M m1 ρ hρ0 hρ1 := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [unilateralProfile]
  · simp [unilateralProfile, hk]

/-- The symmetric profile in which every seller offers `SPA(ρ)`. -/
noncomputable def spaProfile (M : Market) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : Profile M :=
  fun _ => det (SPA ρ hρ0 hρ1)

lemma isSRL_spaProfile_iff {M : Market} {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    {θ : VisitStrategy M} :
    IsSRL M (spaProfile M ρ hρ0 hρ1) θ ↔ IsSR M (fun _ => SPA ρ hρ0 hρ1) θ :=
  isSRL_det_iff M _ θ

lemma isSRL_spaProfile_update_iff {M : Market} {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    {m1 : HierarchicalMech} {θ : VisitStrategy M} :
    IsSRL M (Function.update (spaProfile M ρ hρ0 hρ1) 0 (det m1)) θ ↔
      IsSR M (unilateralProfile M m1 ρ hρ0 hρ1) θ := by
  unfold spaProfile
  rw [update_det (fun _ => SPA ρ hρ0 hρ1), isSRL_det_iff, ← update_spa_eq_unilateral]

/-- The deviation of seller `0` from `SPA(ρ)^m` to the mechanism `m1` raises their revenue in
every sequentially rational continuation, on and off the path. -/
def GainsAlways (M : Market) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m1 : HierarchicalMech) : Prop :=
  ∀ θ θ' : VisitStrategy M, IsSRL M (Function.update (spaProfile M ρ hρ0 hρ1) 0 (det m1)) θ →
    IsSRL M (spaProfile M ρ hρ0 hρ1) θ' →
    lSellerRev M (det (SPA ρ hρ0 hρ1)) θ' 0 < lSellerRev M (det m1) θ 0

/-- Revenue is the same in every sequentially rational continuation after `SPA(ρ)^m` and after a
unilateral deterministic deviation from it, so one profitable pair of continuations suffices. -/
theorem gainsAlways_of_gain {M : Market} {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    {m1 : HierarchicalMech} {θd θb : VisitStrategy M}
    (hd : IsSR M (unilateralProfile M m1 ρ hρ0 hρ1) θd)
    (hb : IsSR M (fun _ => SPA ρ hρ0 hρ1) θb)
    (hlt : sellerRev M (SPA ρ hρ0 hρ1) θb 0 < sellerRev M m1 θd 0) :
    GainsAlways M ρ hρ0 hρ1 m1 := by
  intro θ θ' hθ hθ'
  rw [isSRL_spaProfile_update_iff] at hθ
  rw [isSRL_spaProfile_iff] at hθ'
  rw [lSellerRev_det, lSellerRev_det]
  have h1 := (prop1_payoff_unique M (fun _ => ρ) (fun _ => hρ0) (fun _ => hρ1) hθ' hb).2.2.2 0
  have h2 := (prop2_payoff_unique M m1 ρ hρ0 hρ1 hθ hd).2.2.2 0
  simp only [unilateralProfile, ite_true] at h2
  rw [h1, h2]; exact hlt

theorem GainsAlways.not_equilibrium {M : Market} {ρ : ℝ} {hρ0 : 0 ≤ ρ} {hρ1 : ρ ≤ 1}
    {m1 : HierarchicalMech} (h : GainsAlways M ρ hρ0 hρ1 m1) :
    ¬ IsEquilibrium M (spaProfile M ρ hρ0 hρ1) :=
  not_equilibrium_of_gain 0 (det m1) h

end CompetingLotteries
