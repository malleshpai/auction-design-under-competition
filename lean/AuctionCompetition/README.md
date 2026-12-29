> **Note.** This describes the supporting library as it was written for an **earlier version** of the paper. Theorem numbers, page counts and paths to `.tex` files below refer to that version, and so do the comments inside these files. For what is formalized of the current paper, see [`../README.md`](../README.md).

# Lean 4 Formalization

Lean 4 (`v4.36.0`) + Mathlib formalization for *When Do Competing Sellers Run Standard Auctions?* (`../paper/auction-design-under-competition.tex`, 53 pages) and its Online Appendix (`../paper/online-appendix.tex`, 37 pages).

The library verifies the no-profitable-deviation inequalities and structural propositions from the visit game and revenue formulas for every formal result in the main paper, as well as Corollary 1.1 and Sections 2--3 of the Online Appendix (Propositions 1.1--1.4 and 4.1--4.4 of the Online Appendix are not formalized in Lean). All **1,043 theorems** across the 17-module library (77,398 lines) compile with zero `sorry`, zero `admit`, and zero custom axioms (`AxiomCheck.lean` verifies every theorem depends solely on `propext`, `Classical.choice`, and `Quot.sound`).

**Scope notes:** Equilibrium results are formalized as no-profitable-deviation inequalities rather than via a separate global equilibrium wrapper. Remark 1 and Theorem 5 are formalized through the reduced-form `AnonymousBICMech` interface (the reduction from a raw mechanism to `AnonymousBICMech` is on paper), and `end_to_end_theorem1_merged_bands` takes the merged-band structure as a hypothesis. Numerical benchmarks, figures, and existence of continuations after arbitrary non-hierarchical deviations are outside Lean.

## Modules

| File | Lines | Contents |
|---|---:|---|
| `AuctionCompetition/Defs.lean` | 306 | Standing assumptions (`Market` / Assumption 1, `SmoothMarket` / Online Appendix Assumption 2.1), `HierarchicalMech`, `SPA`, `VisitStrategy`, `effDist`, `alloc`, `surplus`, `payment`, `sellerRev`, `IsSR`, `InverseDemand`, `psi`, `psi1`, `rhoStar`, `W`, `cournotRev`, `curvatureE`, `varpi`, `Xbar`, `BorderFeasible`, `pathRev`. |
| `AuctionCompetition/VisitStage.lean` | 9,814 | **Lemma A.1 & Prop. A.1** (concave potential equivalence, directional derivative, unique symmetric split, continuous/monotone cutoffs $w$), **Prop. 1(i)–(iii)** (rival symmetry, $\Psi = \Delta F \cdot \Delta\sigma$ uniqueness, finite-component localization), and **Lemma 1 / Lemma A.3** (band structure, $q^*$, pool–band bijection, top-reaching bands). |
| `AuctionCompetition/Cournot.lean` | 3,887 | `exists_inverseDemand`, diagonal and generalized tangent bounds, **Prop. 2 & Lemma B.1** (Bulow–Roberts rival-payment Fubini proof, Border inequality, bottom-boundary accounting), **Theorem 1** (interior pools), and **Corollary 1**. |
| `AuctionCompetition/CoveredMarkets.lean` | 3,270 | **Theorem 2** (Case 1 reserve dominance; unified Case 2 proof via $\mu = \min\{a,\mathrm{MR}(mq_0)\}$, Jensen cancellation, and $\Delta_{\mathrm{base}}'(q_0) \le 0$; Virág reserve game), reduced-form **Remark 1** (with arbitrary withholding/burning $B \ge 0$), necessity of $\psi_m(a) \ge 0$, and **Example 1** (truncated Pareto on $[1/2, 1]$). |
| `AuctionCompetition/BindingReserves.lean` | 9,801 | **Theorem 3** (monotone-IVT asking-price `IsSR` split, exact sale-probability collapse to $\rho[(1-q_\rho)^n - (1-t_0)^n] + O(e^2)$, $\rho \in \{0, 1\}$ boundary cases, strict drop in total sales) and core $O(1/n)$ straddling-pool machinery for **Theorem 4**. |
| `AuctionCompetition/Sharpness.lean` | 4,086 | **Online Appendix Props. 2.1–2.3 & Remark 2.1** ($d^3$ expansion, $\bar X = 1 + 1/\varpi(m)$, many-buyers limit $\mathcal{J}$, $E \le 2m$ narrow-band bound, power-law secant-vs-tangent $C^1$ covered-market counterexample for every $X > m+1$), `mbar_finite_for_smooth_F`, and `sup_mbar_infinite`. |
| `AuctionCompetition/Integration.lean` | 943 | End-to-end `IsSR` $\to$ `sellerRev` bridges: `unilateralContinuation_of_isSR`, `end_to_end_theorem2_covered_markets`, `end_to_end_example1`, and `end_to_end_theorem5_many_buyers` (Online Appendix Prop. 2.1(ii)). |
| `AuctionCompetition/FixedPointExistence.lean` | 4,488 | From-scratch Sperner's lemma, Brouwer fixed-point theorem on simplices and products, Nash symmetric mixed equilibrium, **Prop. 1 general SR existence** (`prop2_sr_exists`) for arbitrary profiles in $\mathcal{M}^m$, **Prop. A.1 SR existence & potential maximizer** (`prop1_sr_exists`), and **Definition 1 Stage-3 priority-order Vickrey DSIC + ex-post envelope + interim expectation bridge** (`priorityVickrey_DSIC`, `priorityVickrey_interim_alloc_eq`, `priorityVickrey_interim_surplus_eq`, `priorityVickrey_interim_payment_eq`). |
| `AuctionCompetition/Remark1BIC.lean` | 2,141 | **Appendix B Lemma B.2 (`lem:redform`)** (`AnonymousBICMech.lem_redform`, `bic_quantity_path_reduction`) and **End-to-End Remark 1** (`end_to_end_remark1_bic`) for arbitrary anonymous BIC single-unit mechanisms (allowing visitor-count dependence, ex-post randomization, and entry fees/subsidies) under every SR continuation. |
| `AuctionCompetition/PaperGapsClosure.lean` | 3,671 | Payoff uniqueness for Props. A.1 & 1 (`prop1_payoff_unique`, `prop2_payoff_unique`, `prop2_rival_symmetry_below_rho`), **Lemma A.2** (`lemmaA2_full`), **Lemma A.3** asymptotics & top-reaching converse (`lemmaA3_qStar_asymp`, `lemmaA3_top_reaching_converse`), unconditional `IsSR` **Online Appendix Props. 2.1(i) & 2.2** (`propC1_narrow_pool_induces_interior_band_from_isSR`, `end_to_end_propC1_small_pool`, `end_to_end_theorem3_small_pools`), **Example 1** global $\psi_1 \ge 1273/2673 > 0$ (`example1_psi1_min_pos`), multi-pool merged-band **Theorem 1** & **Corollary 1** (`end_to_end_theorem1_merged_bands`, `end_to_end_corollary1_smaller_seller`), Virág reserve game & $\psi_m(a) \ge 0$ necessity (`end_to_end_virag_reserve_game`, `end_to_end_psi_a_necessary_duopoly`, `end_to_end_psi_a_necessary_large_n`), and **Online Appendix Prop. 2.3** (`end_to_end_propC2_many_buyers_limit`, `end_to_end_sup_mbar_infinite`). |
| `AuctionCompetition/DuopolyAskingPrices.lean` | 10,530 | **Theorem 3** boundary & distributional/welfare effects (`theorem4_rho_one_all_r1`, `asking_price_welfare_and_surplus`), **Proposition 3** (`prop_nowithhold_a0`, `prop_nowithhold_unif_m2n2`, `prop_nowithhold_covered_contrast`), **Online Appendix Corollary 1.1** (`cor_asym_slack_zero`), **Lemma B.3 (`lem:dRH_exact`)** (`prop_dRH_exact`), and **Theorem 4** unconditional large-$n$ duopoly SPA impossibility (`thm_duopoly_uncond_part1`, `thm_duopoly_uncond_a0`, `thm_duopoly_uncond_part2`). |
| `AuctionCompetition/PureAskingFail.lean` | 8,299 | **Online Appendix Lemmas 3.1 & 3.2** (`duopoly_ap_psi_top_le_zero`, `duopoly_ap_top_cutoff_char`, `duopoly_ap_top_ratio_mono`, `thm_duopoly_ap_unique`), **Online Appendix Prop. 3.2(i)** joint continuity of duopoly asking-price payoffs (`apRev_eq_sellerRev`, `apRev_continuous`), and **Online Appendix Prop. 3.1** (`thm_pure_ap_fail_uniform_m2n2`). |
| `AuctionCompetition/LargeMarketLimits.lean` | 4,587 | **Online Appendix Lemma 3.3** (`lem_bottom_boundary_bound`), **Online Appendix Prop. 3.4(i)** (`thm_eps_zero_bic_upper`, `thm_eps_zero_smooth_upper`, `thm_eps_zero_rate_at_zero`, `thm_eps_zero_rate`), and **Online Appendix Prop. 3.4(iii)** McAfee / Peters–Severinov competitive limit (`mcafee_bic_master_rate`, `thm_mcafee_limit_covered`, `thm_mcafee_limit_uncovered`, `thm_mcafee_limit`). |
| `AuctionCompetition/MixedEquilibrium.lean` | 4,368 | **Online Appendix Prop. 3.2** (`thm_mixed_asking_price_eq_exists`, `thm_mixed_exist`: Glicksberg-style Prokhorov existence of symmetric mixed asking-price equilibrium in duopoly) and **Online Appendix Prop. 3.3** (`prop_sz_exist`, `prop_sz_singleton`: Simon–Zame endogenous-sharing-rule symmetric mixed equilibrium on $(\Delta_K)^m$ with elementary penalty-limit measurable selectors). |
| `AuctionCompetition/MixedLargeN.lean` | 3,508 | **Online Appendix Prop. 3.4(ii)** (`thm_mixed_largen_convergence`, `thm_mixed_largen_bottom_support`, `thm_mixed_largen`: large-$n$ convergence $R_1 \to 1$, $\mathrm{BS} \to 0$, $W \to 2$ and persistent bottom support $\sigma_n^*(\{\beta > \epsilon_0\}) \ge c' A(\epsilon_2)^n > 0$ at $a = 0$). |
| `AuctionCompetition/PaperParity.lean` | 202 | Top-level unification bridges connecting **Online Appendix Prop. 3.4(iii)** covered markets to literal `AnonymousBICMech` (`thm_mcafee_limit_covered_anonymousBIC`), **Prop. 3.2** to **Prop. 3.4(ii)** (`thm_mixed_exist_and_largen`), and **Prop. 3.3(iii)** to all three uniqueness classes (`prop_sz_singleton_instances`). |
| `AuctionCompetition/RandomReserve.lean` | 3,497 | **Theorem 5 (`thm:randres`)** & **Corollary 2 (`cor:randres_cases`)**: random-reserve CDF $H^*$, rival and on-path symmetry (`randomReserve_rival_symmetry`, `randomReserve_onPath_sym`), equilibrium against all anonymous BIC deviations under every SR continuation (`thm_random_reserve_eq`, `thm_random_reserve_eq_any_onPath`), covered-market equivalence to $\mathrm{SPA}(\rho^*)$ (`cor_HStar_covered`), uniform $[0, 1]$ and $m = n = 2$ closed forms (`cor_HStar_uniform`, `cor_HStar_uniform_m2n2`), and $H^* = H_1^{n-1}$ factorization and limit laws (`cor_HStar_factorization_and_limits`, `cor_random_reserve_special_cases`). |
| `AxiomCheck.lean` | 71 | Metaprogram auditing every theorem in `AuctionCompetition` (and `CompetingLotteries`) for non-standard axioms. |

## Paper-to-Lean Crosswalk

### Main Paper (`paper/auction-design-under-competition.pdf`, 54 pages)

| Paper Statement | Lean Theorem(s) |
|---|---|
| Assumption 1 (`a:one`) | `Market` (`Defs.lean`) |
| Definition 1 (`def:purestrat`) | `HierarchicalMech` (`Defs.lean`); `priorityVickrey_DSIC`, `priorityVickrey_interim_*_eq` (`FixedPointExistence.lean`) |
| Proposition 1 (`prop:unique`) | `prop2_sr_exists` (`FixedPointExistence.lean`); `vs_prop2_*`, `prop2_*` (`VisitStage.lean`); `prop2_payoff_unique`, `prop2_rival_symmetry_below_rho` (`PaperGapsClosure.lean`) |
| Lemma 1 (`lem:genband`) | `lemma1_band_structure`, `lemma1_pool_band_bijection` (`VisitStage.lean`) |
| Proposition 2 (`prop:path`) | `prop3_quantity_path_rev`, `prop3_border_q` (`Cournot.lean`) |
| Theorem 1 (`thm:cournot`) | `end_to_end_theorem1_interior_pools`, `end_to_end_theorem1_merged_bands` (`PaperGapsClosure.lean`) |
| Corollary 1 (`cor:smaller`) | `end_to_end_corollary1_smaller_seller` (`PaperGapsClosure.lean`) |
| Theorem 2 (`thm:covered`) | `end_to_end_theorem2_covered_markets` (`Integration.lean`); `end_to_end_virag_reserve_game`, `end_to_end_psi_a_necessary_*` (`PaperGapsClosure.lean`) |
| Remark 1 (`rem:bic`) | `AnonymousBICMech.lem_redform`, `end_to_end_remark1_bic` (`Remark1BIC.lean`) |
| Example 1 (`ex:pareto`) | `end_to_end_example1` (`Integration.lean`); `example1_psi1_min_pos` (`PaperGapsClosure.lean`) |
| Theorem 3 (`thm:bind`) & Welfare/Surplus Effects | `theorem3_asking_price_sr`, `theorem3_asking_price_gain`, `theorem3_zero_reserve_fails`, `theorem3_rho_one_fails`, `theorem4_asking_price_lowers_sales` (`BindingReserves.lean`); `theorem4_rho_one_all_r1`, `asking_price_welfare_and_surplus` (`DuopolyAskingPrices.lean`) |
| Proposition 3 (`prop:nowithhold`) | `prop_nowithhold_a0`, `prop_nowithhold_unif_m2n2`, `prop_nowithhold_covered_contrast` (`DuopolyAskingPrices.lean`) |
| Theorem 4 (`thm:duopoly_uncond`) | `thm_duopoly_uncond_part1`, `thm_duopoly_uncond_a0`, `thm_duopoly_uncond_part2` (`DuopolyAskingPrices.lean`) |
| Theorem 5 (`thm:randres`) | `thm_random_reserve_eq`, `thm_random_reserve_eq_any_onPath`, `randomReserve_rival_symmetry`, `randomReserve_onPath_sym` (`RandomReserve.lean`) |
| Corollary 2 (`cor:randres_cases`) | `cor_HStar_covered`, `cor_HStar_uniform`, `cor_HStar_uniform_m2n2`, `cor_HStar_factorization_and_limits`, `cor_random_reserve_special_cases` (`RandomReserve.lean`) |
| Appendix A: Proposition A.1 (`prop:pot`) | `prop1_sr_exists` (`FixedPointExistence.lean`); `vs_sr_iff_maximizes_potential_direct`, `prop1_*` (`VisitStage.lean`); `prop1_payoff_unique` (`PaperGapsClosure.lean`) |
| Appendix A: Lemma A.1 (`lem:deriv`) | `prop1_potential_concave`, `prop1_potential_deriv`, `prop1_potential_strict_midpoint` (`VisitStage.lean`) |
| Appendix A: Lemma A.2 (`lem:loc_detail`) | `lemmaA2_full` (`PaperGapsClosure.lean`) |
| Appendix A: Lemma A.3 (`lem:band_detail`) | `lemmaA3_qStar_asymp`, `lemmaA3_top_reaching_converse` (`PaperGapsClosure.lean`) |
| Appendix B: Lemma B.1 (`lem:path_detail`) | `lemmaB1_rent_lower_bound` (`Cournot.lean`) |
| Appendix B: Lemma B.2 (`lem:redform`) | `AnonymousBICMech.lem_redform` (`Remark1BIC.lean`) |
| Appendix B: Lemma B.3 (`lem:dRH_exact`) | `prop_dRH_exact` (`DuopolyAskingPrices.lean`) |

### Online Appendix (`paper/online-appendix.pdf`, 38 pages)

| Online Appendix Statement | Lean Theorem(s) |
|---|---|
| Section 1: Corollary 1.1 (`cor:asym_slack_zero`) | `cor_asym_slack_zero` (`DuopolyAskingPrices.lean`) |
| Section 2: Assumption 2.1 (`a:two`) | `SmoothMarket` (`Defs.lean`) |
| Section 2: Propositions 2.1–2.3 (`thm:sharp`, `prop:smallpool`, `prop:manybuyers`) & Remark 2.1 (`rem:band_o2`) | `end_to_end_propC1_small_pool`, `end_to_end_theorem3_small_pools`, `end_to_end_propC2_many_buyers_limit`, `end_to_end_sup_mbar_infinite` (`PaperGapsClosure.lean`); `end_to_end_theorem5_many_buyers` (`Integration.lean`); `mbar_finite_for_smooth_F` (`Sharpness.lean`) |
| Section 3: Lemmas 3.1–3.2 (`lem:top_pot`, `lem:ap_unique`) | `duopoly_ap_psi_top_le_zero`, `duopoly_ap_top_cutoff_char`, `duopoly_ap_top_ratio_mono`, `thm_duopoly_ap_unique` (`PureAskingFail.lean`) |
| Section 3: Proposition 3.1 (`prop:pure_ap_fail`) | `thm_pure_ap_fail_uniform_m2n2` (`PureAskingFail.lean`) |
| Section 3: Proposition 3.2 (`thm:mixed_exist`) | `thm_mixed_exist` (`MixedEquilibrium.lean`) |
| Section 3: Proposition 3.3 (`prop:sz_exist`) | `prop_sz_exist`, `prop_sz_singleton` (`MixedEquilibrium.lean`); `prop_sz_singleton_instances` (`PaperParity.lean`) |
| Section 3: Lemma 3.3 (`lem:bottom_bd`) & Proposition 3.4(i) (`thm:largen_res`) | `lem_bottom_boundary_bound`, `thm_eps_zero_bic_upper`, `thm_eps_zero_smooth_upper`, `thm_eps_zero_rate_at_zero`, `thm_eps_zero_rate` (`LargeMarketLimits.lean`) |
| Section 3: Proposition 3.4(ii) (`thm:largen_res`) | `thm_mixed_largen` (`MixedLargeN.lean`); `thm_mixed_exist_and_largen` (`PaperParity.lean`) |
| Section 3: Proposition 3.4(iii) (`thm:largen_res`) | `thm_mcafee_limit` (`LargeMarketLimits.lean`); `thm_mcafee_limit_covered_anonymousBIC` (`PaperParity.lean`) |
