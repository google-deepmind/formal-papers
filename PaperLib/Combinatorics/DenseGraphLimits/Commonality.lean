module

public import PaperLib.Combinatorics.DenseGraphLimits.Operations
public import TauCeti.Combinatorics.DenseGraphLimits.Sampling.Finite
public import TauCeti.Combinatorics.DenseGraphLimits.StepGraphon.FiniteGraph.Basic

import PaperLib.Combinatorics.DenseGraphLimits.InducedDensity
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Closeness

/-!
# Ramsey Multiplicity and Common Graphs

For a finite simple graph `H` on vertex set `V` and a host order `n : ℕ`, the **Ramsey
multiplicity** `M(H, n)` (`SimpleGraph.ramseyMultiplicity H n`) is the minimum over all host graphs
`G : SimpleGraph (Fin n)` of the total number of monochromatic labelled copies
`G.labelledCopyCount H + Gᶜ.labelledCopyCount H` (`SimpleGraph.monochromaticLabelledCopyCount H G`).

Averaging over all `n + 1` induced `n`-vertex subgraphs of an optimal `(n + 1)`-vertex host shows
that the normalized sequence `M(H, n) / (n)_{|V|}` is monotone nondecreasing for `|V| ≤ n`.
Sampling `G(n, W)` from an arbitrary graphon `W` on any probability space `(Ω, μ)` yields the
upper bound `M(H, n) / (n)_{|V|} ≤ t(H, W) + t(H, Wᶜ)`, and specializing to the constant
`1 / 2`-graphon bounds the sequence by `2 ^ (1 - |E(H)|)`. Consequently, the limit
`C(H) = lim_{n → ∞} M(H, n) / (n)_{|V|} = lim_{n → ∞} M(H, n) / n^{|V|}`
(`SimpleGraph.ramseyMultiplicityConst H`) exists and satisfies `C(H) ≤ 2 ^ (1 - |E(H)|)`.

A graph `H` is **common** (`SimpleGraph.IsCommon H`) if `C(H) = 2 ^ (1 - |E(H)|)`, meaning that
asymptotically no two-coloring of the edges of `K_n` has fewer monochromatic copies of `H` than a
uniform random coloring. By finite-graph step-graphon representation and complement closeness,
commonality is equivalent to the analytic graphon inequality
`2 ^ (1 - |E(H)|) ≤ t(H, W) + t(H, Wᶜ)` for all graphons `W` on `([0, 1], volume)` (and hence on
arbitrary probability spaces), and to the asymptotic finite homomorphism-density lower bound.

## Main declarations

- `SimpleGraph.monochromaticLabelledCopyCount`, `SimpleGraph.ramseyMultiplicity`,
  `SimpleGraph.mul_ramseyMultiplicity_le_mul_ramseyMultiplicity_succ`,
  `SimpleGraph.ramseyMultiplicity_div_descFactorial_mono`: monochromatic labelled copy count,
  Ramsey multiplicity `M(H, n)`, and averaging monotonicity of `M(H, n) / (n)_{|V|}`.
- `TauCeti.DenseGraphLimits.sampleMass_compl`,
  `TauCeti.DenseGraphLimits.integral_injHomDensity_compl_sampleGraph`,
  `TauCeti.DenseGraphLimits.ramseyMultiplicity_div_descFactorial_le_homDensity_add_compl`,
  `TauCeti.DenseGraphLimits.ramseyMultiplicity_div_descFactorial_le_two_pow`: complement sampling
  symmetry and graphon / random-coloring upper bounds on `M(H, n) / (n)_{|V|}`.
- `SimpleGraph.ramseyMultiplicityConst`, `SimpleGraph.tendsto_ramseyMultiplicity_div_descFactorial`,
  `SimpleGraph.tendsto_ramseyMultiplicity_div_pow`,
  `TauCeti.DenseGraphLimits.ramseyMultiplicityConst_le_homDensity_add_compl`,
  `TauCeti.DenseGraphLimits.ramseyMultiplicityConst_le`: existence and convergence of the Ramsey
  multiplicity constant `C(H)` and its graphon upper bound.
- `TauCeti.DenseGraphLimits.homDensity_finiteGraphGraphon_compl_sub_homDensityFin_compl_le`,
  `SimpleGraph.IsCommon`,
  `TauCeti.DenseGraphLimits.isCommon_of_forall_homDensity_add_compl_unitInterval`,
  `TauCeti.DenseGraphLimits.isCommon_iff_forall_homDensity_add_compl_unitInterval`,
  `SimpleGraph.IsCommon.two_pow_le_homDensity_add_compl`,
  `TauCeti.DenseGraphLimits.isCommon_tfae`: step-graphon complement closeness and full
  characterization of common graphs.
- `SimpleGraph.isCommon_bot`, `SimpleGraph.isCommon_top_fin_three`,
  `SimpleGraph.triangleWithPendant`, `SimpleGraph.not_isCommon_triangleWithPendant`,
  `SimpleGraph.exists_isCommon`, `SimpleGraph.exists_not_isCommon`: positive (edgeless graphs and
  `K₃` via Goodman's bound) and negative (`K₃` with a pendant edge via Sidorenko's 2-block graphon)
  commonality witnesses.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set
open scoped Topology unitInterval

/-! ### 1. Monochromatic labelled copy counts, Ramsey multiplicity, and averaging monotonicity -/

namespace SimpleGraph

section RamseyMultiplicity

variable {V W : Type*} [Fintype V] [Fintype W]

/-- The total number of monochromatic labelled copies of `H` in the 2-coloring `(G, Gᶜ)` of the
complete graph on `W`. -/
def monochromaticLabelledCopyCount (H : SimpleGraph V) (G : SimpleGraph W) : ℕ :=
  G.labelledCopyCount H + Gᶜ.labelledCopyCount H

/-- Definitional unfolding of `SimpleGraph.monochromaticLabelledCopyCount`. -/
theorem monochromaticLabelledCopyCount_def (H : SimpleGraph V) (G : SimpleGraph W) :
    H.monochromaticLabelledCopyCount G = G.labelledCopyCount H + Gᶜ.labelledCopyCount H := by
  rfl

@[simp, grind =]
theorem monochromaticLabelledCopyCount_compl (H : SimpleGraph V) (G : SimpleGraph W) :
    H.monochromaticLabelledCopyCount Gᶜ = H.monochromaticLabelledCopyCount G := by
  rw [monochromaticLabelledCopyCount_def, monochromaticLabelledCopyCount_def, compl_compl, add_comm]

private theorem labelledCopyCount_congr_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (G : SimpleGraph W) :
    G.labelledCopyCount H₁ = G.labelledCopyCount H₂ := by
  classical
  rw [← H₁.card_injective_hom_eq_labelledCopyCount G,
    ← H₂.card_injective_hom_eq_labelledCopyCount G]
  refine Nat.card_congr
    { toFun := fun ψ ↦ ⟨ψ.val.comp φ.symm.toHom, ψ.property.comp φ.symm.injective⟩
      invFun := fun ψ ↦ ⟨ψ.val.comp φ.toHom, ψ.property.comp φ.injective⟩
      left_inv := fun ψ ↦ Subtype.ext <| RelHom.ext fun v ↦ by simp
      right_inv := fun ψ ↦ Subtype.ext <| RelHom.ext fun v ↦ by simp }

private theorem labelledCopyCount_congr_right {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (H : SimpleGraph V) {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) :
    G₁.labelledCopyCount H = G₂.labelledCopyCount H := by
  classical
  rw [← H.card_injective_hom_eq_labelledCopyCount G₁,
    ← H.card_injective_hom_eq_labelledCopyCount G₂]
  refine Nat.card_congr
    { toFun := fun ψ ↦ ⟨φ.toHom.comp ψ.val, φ.injective.comp ψ.property⟩
      invFun := fun ψ ↦ ⟨φ.symm.toHom.comp ψ.val, φ.symm.injective.comp ψ.property⟩
      left_inv := fun ψ ↦ Subtype.ext <| RelHom.ext fun v ↦ by simp
      right_inv := fun ψ ↦ Subtype.ext <| RelHom.ext fun v ↦ by simp }

private def isoCompl {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂}
    (φ : G₁ ≃g G₂) : G₁ᶜ ≃g G₂ᶜ where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro a b
    simp [compl_adj, φ.injective.eq_iff, φ.map_rel_iff]

/-- Isomorphic pattern graphs have the same monochromatic labelled copy count in any host. -/
theorem monochromaticLabelledCopyCount_congr_left {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (G : SimpleGraph W) :
    H₁.monochromaticLabelledCopyCount G = H₂.monochromaticLabelledCopyCount G := by
  rw [monochromaticLabelledCopyCount_def, monochromaticLabelledCopyCount_def,
    labelledCopyCount_congr_left φ G, labelledCopyCount_congr_left φ Gᶜ]

/-- Isomorphic host graphs yield the same monochromatic labelled copy count for any pattern. -/
theorem monochromaticLabelledCopyCount_congr_right {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (H : SimpleGraph V) {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) :
    H.monochromaticLabelledCopyCount G₁ = H.monochromaticLabelledCopyCount G₂ := by
  rw [monochromaticLabelledCopyCount_def, monochromaticLabelledCopyCount_def,
    labelledCopyCount_congr_right H φ, labelledCopyCount_congr_right H (isoCompl φ)]

/-- The **Ramsey multiplicity** `M(H, n)` of a finite simple graph `H` at order `n`: the minimum
number of monochromatic labelled copies of `H` over all 2-colorings `(G, Gᶜ)` of `K_n`. -/
def ramseyMultiplicity (H : SimpleGraph V) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.image fun G : SimpleGraph (Fin n) ↦ H.monochromaticLabelledCopyCount G).min'
    (Finset.image_nonempty.2 Finset.univ_nonempty)

/-- The Ramsey multiplicity `M(H, n)` is at most the monochromatic labelled copy count of `H` in
every graph `G` on `Fin n`. -/
theorem ramseyMultiplicity_le (H : SimpleGraph V) {n : ℕ} (G : SimpleGraph (Fin n)) :
    H.ramseyMultiplicity n ≤ H.monochromaticLabelledCopyCount G := by
  classical
  rw [ramseyMultiplicity]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ G))

/-- There exists a host graph on `Fin n` attaining the Ramsey multiplicity `M(H, n)`. -/
theorem exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity (H : SimpleGraph V) (n : ℕ) :
    ∃ G : SimpleGraph (Fin n), H.monochromaticLabelledCopyCount G = H.ramseyMultiplicity n := by
  classical
  have hmem : H.ramseyMultiplicity n ∈
      Finset.univ.image fun G : SimpleGraph (Fin n) ↦ H.monochromaticLabelledCopyCount G :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨G, _, hG⟩
  exact ⟨G, hG⟩

/-- Isomorphic pattern graphs have equal Ramsey multiplicities at every order `n`. -/
theorem ramseyMultiplicity_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) (n : ℕ) :
    H₁.ramseyMultiplicity n = H₂.ramseyMultiplicity n := by
  refine le_antisymm ?_ ?_
  · obtain ⟨G, hG⟩ := exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity H₂ n
    rw [← hG, ← monochromaticLabelledCopyCount_congr_left φ G]
    exact ramseyMultiplicity_le H₁ G
  · obtain ⟨G, hG⟩ := exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity H₁ n
    rw [← hG, monochromaticLabelledCopyCount_congr_left φ G]
    exact ramseyMultiplicity_le H₂ G

/-- Every Ramsey multiplicity `M(H, n)` is bounded above by `2 * (n)_{|V|}`. -/
theorem ramseyMultiplicity_le_two_mul_descFactorial (H : SimpleGraph V) (n : ℕ) :
    H.ramseyMultiplicity n ≤ 2 * n.descFactorial (Fintype.card V) := by
  have hle := ramseyMultiplicity_le H (⊥ : SimpleGraph (Fin n))
  rw [monochromaticLabelledCopyCount_def, ← H.card_injective_hom_eq_labelledCopyCount,
    ← H.card_injective_hom_eq_labelledCopyCount] at hle
  have h1 := H.card_injective_hom_le (⊥ : SimpleGraph (Fin n))
  have h2 := H.card_injective_hom_le (⊥ : SimpleGraph (Fin n))ᶜ
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1 h2
  omega

/-- Double counting labelled copies of `H` in `G : SimpleGraph (Fin (n + 1))` across the `n + 1`
induced vertex-deleted subgraphs `G.comap i.succAbove`. -/
private theorem sum_labelledCopyCount_comap_succAbove (H : SimpleGraph V) {n : ℕ}
    (G : SimpleGraph (Fin (n + 1))) :
    ∑ i : Fin (n + 1), (G.comap i.succAbove).labelledCopyCount H =
      (n + 1 - Fintype.card V) * G.labelledCopyCount H := by
  classical
  let succEquiv : ∀ i : Fin (n + 1), Fin n ≃ {x : Fin (n + 1) // x ≠ i} := fun i ↦
    Equiv.ofBijective (fun j ↦ ⟨i.succAbove j, Fin.succAbove_ne i j⟩)
      ⟨fun j₁ j₂ h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ by
          have hmem : x ∈ Set.range i.succAbove := by
            rw [Fin.range_succAbove]
            exact hx
          rcases hmem with ⟨j, hj⟩
          exact ⟨j, Subtype.ext hj⟩⟩
  have hsucc_symm : ∀ (i : Fin (n + 1)) (x : {x : Fin (n + 1) // x ≠ i}),
      i.succAbove ((succEquiv i).symm x) = x.val := fun i x ↦
    congrArg Subtype.val ((succEquiv i).apply_symm_apply x)
  let LHS := Σ i : Fin (n + 1), Copy H (G.comap i.succAbove)
  let RHS := {p : Copy H G × Fin (n + 1) // p.2 ∉ Set.range p.1}
  have heq : LHS ≃ RHS :=
    { toFun := fun ⟨i, c⟩ ↦
        ⟨(⟨⟨i.succAbove ∘ c, fun {_ _} hab ↦ c.toHom.map_rel hab⟩,
            Fin.succAbove_right_injective.comp c.injective⟩, i),
          by
            rintro ⟨v, hv⟩
            exact Fin.succAbove_ne i (c v) hv⟩
      invFun := fun ⟨⟨c, i⟩, hi⟩ ↦
        ⟨i,
          ⟨⟨fun v ↦ (succEquiv i).symm ⟨c v, fun h ↦ hi ⟨v, h⟩⟩, fun {u v} huv ↦ by
              rw [comap_adj, hsucc_symm, hsucc_symm]
              exact c.toHom.map_rel huv⟩,
            fun u v huv ↦ by
              have h1 : i.succAbove ((succEquiv i).symm ⟨c u, fun h ↦ hi ⟨u, h⟩⟩) =
                  i.succAbove ((succEquiv i).symm ⟨c v, fun h ↦ hi ⟨v, h⟩⟩) :=
                congrArg i.succAbove huv
              rw [hsucc_symm, hsucc_symm] at h1
              exact c.injective h1⟩⟩
      left_inv := fun ⟨i, c⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq ?_)
        refine Copy.ext fun v ↦ ?_
        exact (succEquiv i).symm_apply_apply (c v)
      right_inv := fun ⟨⟨c, i⟩, hi⟩ ↦ by
        refine Subtype.ext (Prod.ext ?_ rfl)
        refine Copy.ext fun v ↦ ?_
        exact hsucc_symm i ⟨c v, fun h ↦ hi ⟨v, h⟩⟩ }
  have hLHS : Fintype.card LHS =
      ∑ i : Fin (n + 1), (G.comap i.succAbove).labelledCopyCount H := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← H.card_injective_hom_eq_labelledCopyCount, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun c ↦ ⟨c.toHom, c.injective⟩
        invFun := fun f ↦ ⟨f.val, f.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hRHS : Fintype.card RHS = (n + 1 - Fintype.card V) * G.labelledCopyCount H := by
    have hsigma : RHS ≃ Σ c : Copy H G, {i : Fin (n + 1) // i ∉ Set.range c} :=
      { toFun := fun ⟨⟨c, i⟩, hi⟩ ↦ ⟨c, ⟨i, hi⟩⟩
        invFun := fun ⟨c, ⟨i, hi⟩⟩ ↦ ⟨⟨c, i⟩, hi⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hsigma, Fintype.card_sigma]
    have hfib : ∀ c : Copy H G,
        Fintype.card {i : Fin (n + 1) // i ∉ Set.range c} = n + 1 - Fintype.card V := by
      intro c
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      have hcard : Fintype.card {i : Fin (n + 1) // i ∈ Set.range c} = Fintype.card V :=
        Fintype.card_congr (Equiv.ofInjective (⇑c) c.injective).symm
      rw [hcard]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
    rw [← H.card_injective_hom_eq_labelledCopyCount, Nat.card_eq_fintype_card]
    exact Fintype.card_congr
      { toFun := fun c ↦ ⟨c.toHom, c.injective⟩
        invFun := fun f ↦ ⟨f.val, f.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← hLHS, Fintype.card_congr heq, hRHS]

/-- **Averaging monotonicity of Ramsey multiplicity**: deleting each vertex of an optimal
`(n + 1)`-vertex host shows `(n + 1) * M(H, n) ≤ (n + 1 - |V(H)|) * M(H, n + 1)` for every
`n : ℕ`. -/
theorem mul_ramseyMultiplicity_le_mul_ramseyMultiplicity_succ (H : SimpleGraph V) (n : ℕ) :
    (n + 1) * H.ramseyMultiplicity n ≤
      (n + 1 - Fintype.card V) * H.ramseyMultiplicity (n + 1) := by
  obtain ⟨G, hG⟩ := exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity H (n + 1)
  have hcompl_comap : ∀ i : Fin (n + 1),
      (G.comap i.succAbove)ᶜ = Gᶜ.comap i.succAbove := by
    intro i
    ext u v
    simp [Fin.succAbove_right_injective.eq_iff]
  have hsum :
      ∑ i : Fin (n + 1), H.monochromaticLabelledCopyCount (G.comap i.succAbove) =
        (n + 1 - Fintype.card V) * H.monochromaticLabelledCopyCount G := by
    simp_rw [monochromaticLabelledCopyCount_def, hcompl_comap, Finset.sum_add_distrib,
      sum_labelledCopyCount_comap_succAbove, ← mul_add]
  have hle : (n + 1) * H.ramseyMultiplicity n ≤
      ∑ i : Fin (n + 1), H.monochromaticLabelledCopyCount (G.comap i.succAbove) := by
    calc (n + 1) * H.ramseyMultiplicity n
        = ∑ _i : Fin (n + 1), H.ramseyMultiplicity n := by simp
      _ ≤ ∑ i : Fin (n + 1), H.monochromaticLabelledCopyCount (G.comap i.succAbove) :=
        Finset.sum_le_sum fun i _ ↦ ramseyMultiplicity_le H (G.comap i.succAbove)
  rw [← hG, ← hsum]
  exact hle

/-- The normalized Ramsey multiplicity `M(H, n) / (n)_{|V|}` is monotone nondecreasing for
`|V| ≤ m ≤ n`. -/
theorem ramseyMultiplicity_div_descFactorial_mono (H : SimpleGraph V) {m n : ℕ}
    (hm : Fintype.card V ≤ m) (hmn : m ≤ n) :
    (H.ramseyMultiplicity m : ℝ) / (m.descFactorial (Fintype.card V) : ℝ) ≤
      (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    refine ih.trans ?_
    have hk : Fintype.card V ≤ k := hm.trans hmk
    have hstep := mul_ramseyMultiplicity_le_mul_ramseyMultiplicity_succ H k
    have hstepR : ((k + 1 : ℕ) : ℝ) * (H.ramseyMultiplicity k : ℝ) ≤
        ((k + 1 - Fintype.card V : ℕ) : ℝ) * (H.ramseyMultiplicity (k + 1) : ℝ) := by
      exact_mod_cast hstep
    have hdesc_id : (k + 1) * k.descFactorial (Fintype.card V) =
        (k + 1 - Fintype.card V) * (k + 1).descFactorial (Fintype.card V) :=
      (Nat.succ_descFactorial k (Fintype.card V)).symm
    have hdesc_idR : ((k + 1 : ℕ) : ℝ) * (k.descFactorial (Fintype.card V) : ℝ) =
        ((k + 1 - Fintype.card V : ℕ) : ℝ) * ((k + 1).descFactorial (Fintype.card V) : ℝ) := by
      exact_mod_cast hdesc_id
    have hpos_k : (0 : ℝ) < (k.descFactorial (Fintype.card V) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr hk
    have hpos_k1 : (0 : ℝ) < ((k + 1).descFactorial (Fintype.card V) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (hk.trans (Nat.le_succ k))
    have hpos_sub : (0 : ℝ) < ((k + 1 - Fintype.card V : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (Nat.lt_succ_of_le hk)
    rw [div_le_div_iff₀ hpos_k hpos_k1]
    have hmul : ((k + 1 - Fintype.card V : ℕ) : ℝ) *
        ((H.ramseyMultiplicity k : ℝ) * ((k + 1).descFactorial (Fintype.card V) : ℝ)) ≤
      ((k + 1 - Fintype.card V : ℕ) : ℝ) *
        ((H.ramseyMultiplicity (k + 1) : ℝ) * (k.descFactorial (Fintype.card V) : ℝ)) := by
      calc ((k + 1 - Fintype.card V : ℕ) : ℝ) *
            ((H.ramseyMultiplicity k : ℝ) * ((k + 1).descFactorial (Fintype.card V) : ℝ))
          = (H.ramseyMultiplicity k : ℝ) *
              (((k + 1 - Fintype.card V : ℕ) : ℝ) *
                ((k + 1).descFactorial (Fintype.card V) : ℝ)) := by ring
        _ = (H.ramseyMultiplicity k : ℝ) *
              (((k + 1 : ℕ) : ℝ) * (k.descFactorial (Fintype.card V) : ℝ)) := by rw [hdesc_idR]
        _ = (((k + 1 : ℕ) : ℝ) * (H.ramseyMultiplicity k : ℝ)) *
              (k.descFactorial (Fintype.card V) : ℝ) := by ring
        _ ≤ (((k + 1 - Fintype.card V : ℕ) : ℝ) * (H.ramseyMultiplicity (k + 1) : ℝ)) *
              (k.descFactorial (Fintype.card V) : ℝ) :=
            mul_le_mul_of_nonneg_right hstepR hpos_k.le
        _ = ((k + 1 - Fintype.card V : ℕ) : ℝ) *
              ((H.ramseyMultiplicity (k + 1) : ℝ) * (k.descFactorial (Fintype.card V) : ℝ)) := by
            ring
    exact le_of_mul_le_mul_left hmul hpos_sub

end RamseyMultiplicity

end SimpleGraph

/-! ### 2. Graphon sampling upper bound and Ramsey multiplicity constant -/

namespace TauCeti

namespace DenseGraphLimits

section SamplingUpperBound

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Sampling the complement graph `Gᶜ` from a graphon `W` has the same probability mass as sampling
`G` from the complement graphon `W.compl`. -/
theorem sampleMass_compl {n : ℕ} (W : Graphon Ω μ) (G : SimpleGraph (Fin n)) :
    sampleMass W Gᶜ = sampleMass W.compl G := by
  rw [← indHomDensity_fin_eq_sampleMass, ← indHomDensity_fin_eq_sampleMass]
  exact (indHomDensity_of_eq_one_sub_eq_compl G (W := W) (Wc := W.compl)
    (fun x y ↦ Graphon.compl_apply W x y)).symm

/-- The expected injective homomorphism density of `H` in the complement `Gᶜ` of a `W`-random graph
`G ~ sampleGraph W n` equals `homDensity H W.compl` whenever `|V(H)| ≤ n`. -/
theorem integral_injHomDensity_compl_sampleGraph (W : Graphon Ω μ)
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ}
    (hn : Fintype.card V ≤ n) :
    ∫ G, injHomDensity H Gᶜ ∂sampleGraph W n = homDensity H W.compl := by
  classical
  have h1 : ∫ G, injHomDensity H Gᶜ ∂sampleGraph W n =
      ∫ G, injHomDensity H G ∂sampleGraph W.compl n := by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    let eCompl : SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) :=
      { toFun := fun G ↦ Gᶜ
        invFun := fun G ↦ Gᶜ
        left_inv := compl_compl
        right_inv := compl_compl }
    have hcomp :
        ∑ G : SimpleGraph (Fin n), (sampleGraph W n).real {G} • injHomDensity H Gᶜ =
          ∑ G : SimpleGraph (Fin n), (sampleGraph W n).real {Gᶜ} • injHomDensity H G :=
      Fintype.sum_equiv eCompl
        (fun G ↦ (sampleGraph W n).real {G} • injHomDensity H Gᶜ)
        (fun G ↦ (sampleGraph W n).real {Gᶜ} • injHomDensity H G)
        (fun G ↦ by simp [eCompl])
    rw [hcomp]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    simp only [measureReal_def, sampleGraph_singleton, sampleMass_compl]
  rw [h1, integral_injHomDensity_sampleGraph W.compl H hn]

/-- **Graphon upper bound on finite Ramsey multiplicity**: for any graphon `W` on any probability
space `(Ω, μ)` and any `n ≥ |V(H)|`, `M(H, n) / (n)_{|V|} ≤ t(H, W) + t(H, Wᶜ)`. -/
theorem ramseyMultiplicity_div_descFactorial_le_homDensity_add_compl
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon Ω μ) {n : ℕ} (hn : Fintype.card V ≤ n) :
    (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) ≤
      homDensity H W + homDensity H W.compl := by
  have hpoint : ∀ G : SimpleGraph (Fin n),
      (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) ≤
        injHomDensity H G + injHomDensity H Gᶜ := by
    intro G
    rw [injHomDensity_eq_labelledCopyCount_div, injHomDensity_eq_labelledCopyCount_div,
      Fintype.card_fin, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hle := H.ramseyMultiplicity_le G
    rw [SimpleGraph.monochromaticLabelledCopyCount_def] at hle
    exact_mod_cast hle
  have hint := integral_mono (μ := sampleGraph W n) (integrable_const _) Integrable.of_finite hpoint
  rw [integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_injHomDensity_sampleGraph W H hn,
    integral_injHomDensity_compl_sampleGraph W H hn] at hint
  exact hint

/-- **Random-coloring upper bound on finite Ramsey multiplicity**: for every `n ≥ |V(H)|`,
`M(H, n) / (n)_{|V|} ≤ 2 ^ (1 - |E(H)|)`. -/
theorem ramseyMultiplicity_div_descFactorial_le_two_pow
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ}
    (hn : Fintype.card V ≤ n) :
    (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) ≤
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) := by
  let half : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hcompl : (Graphon.const (volume : Measure I) half).compl =
      Graphon.const (volume : Measure I) half := by
    ext x y
    simp only [Graphon.compl_apply, Graphon.const_apply, half]
    norm_num
  have hle := ramseyMultiplicity_div_descFactorial_le_homDensity_add_compl H
    (Graphon.const (volume : Measure I) half) hn
  rw [hcompl, homDensity_const] at hle
  refine hle.trans_eq ?_
  have hhalf : (half : ℝ) = (2 : ℝ)⁻¹ := by simp [half]
  rw [hhalf, ← two_mul, inv_pow, ← zpow_natCast, ← zpow_neg, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_one, div_eq_mul_inv, ← zpow_neg]

end SamplingUpperBound

end DenseGraphLimits

end TauCeti

/-! ### 3. The Ramsey multiplicity constant and its convergence -/

namespace SimpleGraph

section RamseyMultiplicityConst

variable {V : Type*} [Fintype V]

/-- The **Ramsey multiplicity constant** `C(H)` of a finite simple graph `H`, defined as the
supremum (and limit) of the nondecreasing sequence `M(H, n) / (n)_{|V(H)|}` for `n ≥ |V(H)|`. -/
def ramseyMultiplicityConst (H : SimpleGraph V) : ℝ :=
  sSup (Set.range fun k : ℕ ↦
    (H.ramseyMultiplicity (Fintype.card V + k) : ℝ) /
      ((Fintype.card V + k).descFactorial (Fintype.card V) : ℝ))

private theorem ramseyMultiplicity_seq_mono (H : SimpleGraph V) :
    Monotone (fun k : ℕ ↦
      (H.ramseyMultiplicity (Fintype.card V + k) : ℝ) /
        ((Fintype.card V + k).descFactorial (Fintype.card V) : ℝ)) := by
  intro a b hab
  exact H.ramseyMultiplicity_div_descFactorial_mono (Nat.le_add_right _ _)
    (Nat.add_le_add_left hab _)

private theorem ramseyMultiplicity_seq_bddAbove (H : SimpleGraph V) :
    BddAbove (Set.range fun k : ℕ ↦
      (H.ramseyMultiplicity (Fintype.card V + k) : ℝ) /
        ((Fintype.card V + k).descFactorial (Fintype.card V) : ℝ)) := by
  classical
  refine ⟨(2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact TauCeti.DenseGraphLimits.ramseyMultiplicity_div_descFactorial_le_two_pow H
    (Nat.le_add_right _ _)

/-- The normalized Ramsey multiplicity `M(H, n) / (n)_{|V(H)|}` converges to `C(H)` as `n → ∞`. -/
theorem tendsto_ramseyMultiplicity_div_descFactorial (H : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ))
      atTop (𝓝 H.ramseyMultiplicityConst) := by
  have hshift : Tendsto
      (fun k : ℕ ↦
        (H.ramseyMultiplicity (k + Fintype.card V) : ℝ) /
          ((k + Fintype.card V).descFactorial (Fintype.card V) : ℝ))
      atTop (𝓝 H.ramseyMultiplicityConst) := by
    have h0 : Tendsto
        (fun k : ℕ ↦
          (H.ramseyMultiplicity (Fintype.card V + k) : ℝ) /
            ((Fintype.card V + k).descFactorial (Fintype.card V) : ℝ))
        atTop (𝓝 H.ramseyMultiplicityConst) :=
      tendsto_atTop_ciSup (ramseyMultiplicity_seq_mono H) (ramseyMultiplicity_seq_bddAbove H)
    refine h0.congr fun k ↦ ?_
    rw [Nat.add_comm]
  exact (tendsto_add_atTop_iff_nat (Fintype.card V)).mp hshift

/-- The ratio `(n)_{k} / n^k` converges to `1` as `n → ∞`. -/
private theorem tendsto_descFactorial_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hstep : (fun n : ℕ ↦ (n.descFactorial (k + 1) : ℝ) / (n : ℝ) ^ (k + 1)) =ᶠ[atTop]
        fun n : ℕ ↦ ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n by omega).ne'
      have hkn : k ≤ n := by omega
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hkn, pow_succ]
      field_simp [hn0]
    have hlim : Tendsto (fun n : ℕ ↦
        ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * (1 - (k : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (k : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
      have hsub : Tendsto (fun n : ℕ ↦ 1 - (k : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      simpa using ih.mul hsub
    exact hlim.congr' hstep.symm

/-- The unadjusted ratio `M(H, n) / n^{|V(H)|}` also converges to `C(H)` as `n → ∞`. -/
theorem tendsto_ramseyMultiplicity_div_pow (H : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ (H.ramseyMultiplicity n : ℝ) / (n : ℝ) ^ Fintype.card V)
      atTop (𝓝 H.ramseyMultiplicityConst) := by
  have hprod : Tendsto (fun n : ℕ ↦
      ((H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ)) *
        ((n.descFactorial (Fintype.card V) : ℝ) / (n : ℝ) ^ Fintype.card V))
      atTop (𝓝 H.ramseyMultiplicityConst) := by
    simpa using (tendsto_ramseyMultiplicity_div_descFactorial H).mul
      (tendsto_descFactorial_div_pow (Fintype.card V))
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hn
  have hdesc : (n.descFactorial (Fintype.card V) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hn).ne'
  field_simp [hdesc]

/-- The Ramsey multiplicity constant `C(H)` is nonnegative. -/
theorem ramseyMultiplicityConst_nonneg (H : SimpleGraph V) :
    0 ≤ H.ramseyMultiplicityConst :=
  ge_of_tendsto (tendsto_ramseyMultiplicity_div_descFactorial H)
    (Eventually.of_forall fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Isomorphic finite simple graphs have equal Ramsey multiplicity constants. -/
theorem ramseyMultiplicityConst_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) :
    H₁.ramseyMultiplicityConst = H₂.ramseyMultiplicityConst := by
  have hcard : Fintype.card V₁ = Fintype.card V₂ := Fintype.card_congr φ.toEquiv
  have h1 := tendsto_ramseyMultiplicity_div_descFactorial H₁
  have h2 := tendsto_ramseyMultiplicity_div_descFactorial H₂
  have heq : (fun n : ℕ ↦ (H₁.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V₁) : ℝ)) =
      fun n : ℕ ↦ (H₂.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V₂) : ℝ) := by
    funext n
    rw [ramseyMultiplicity_congr φ n, hcard]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

end RamseyMultiplicityConst

end SimpleGraph

namespace TauCeti

namespace DenseGraphLimits

section RamseyConstBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {V : Type*} [Fintype V]

/-- **Graphon upper bound on `C(H)`**: for every graphon `W` on any probability space `(Ω, μ)`,
`C(H) ≤ t(H, W) + t(H, Wᶜ)`. -/
theorem ramseyMultiplicityConst_le_homDensity_add_compl (H : SimpleGraph V) [DecidableRel H.Adj]
    (W : Graphon Ω μ) :
    H.ramseyMultiplicityConst ≤ homDensity H W + homDensity H W.compl :=
  le_of_tendsto (SimpleGraph.tendsto_ramseyMultiplicity_div_descFactorial H)
    (by
      filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hn
      exact ramseyMultiplicity_div_descFactorial_le_homDensity_add_compl H W hn)

/-- **Random-coloring upper bound on `C(H)`**: `C(H) ≤ 2 ^ (1 - |E(H)|)` for every finite simple
graph `H`. -/
theorem ramseyMultiplicityConst_le (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.ramseyMultiplicityConst ≤ (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) :=
  le_of_tendsto (SimpleGraph.tendsto_ramseyMultiplicity_div_descFactorial H)
    (by
      filter_upwards [eventually_ge_atTop (Fintype.card V)] with n hn
      exact ramseyMultiplicity_div_descFactorial_le_two_pow H hn)

end RamseyConstBounds

/-! ### 4. Step-graphon complement closeness and commonality characterization -/

section ComplementStepCloseness

variable {V : Type*} [Fintype V]

private theorem homDensity_finiteGraphGraphon_compl_eq_sum
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    homDensity H (finiteGraphGraphon G).compl =
      (∑ ψ : V → Fin n,
          if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) /
        (n : ℝ) ^ Fintype.card V := by
  have hcompl_val : ∀ x y : I,
      (finiteGraphGraphon G).compl x y =
        if G.Adj ⟨TauCeti.unitInterval.cellIdx n x, TauCeti.unitInterval.cellIdx_lt hn x⟩
          ⟨TauCeti.unitInterval.cellIdx n y, TauCeti.unitInterval.cellIdx_lt hn y⟩
        then 0 else 1 := by
    intro x y
    rw [Graphon.compl_apply, finiteGraphGraphon_apply_fin G hn x y]
    split_ifs <;> norm_num
  have hprod : ∀ x : V → I,
      ∏ e ∈ H.edgeFinset, edgeFactor (finiteGraphGraphon G).compl x e =
        if ∀ a b, H.Adj a b →
            ¬ G.Adj ⟨TauCeti.unitInterval.cellIdx n (x a), TauCeti.unitInterval.cellIdx_lt hn (x a)⟩
              ⟨TauCeti.unitInterval.cellIdx n (x b), TauCeti.unitInterval.cellIdx_lt hn (x b)⟩
        then (1 : ℝ) else 0 := by
    intro x
    let p : Sym2 V → Prop := Sym2.lift
      ⟨fun a b ↦
          ¬ G.Adj ⟨TauCeti.unitInterval.cellIdx n (x a), TauCeti.unitInterval.cellIdx_lt hn (x a)⟩
            ⟨TauCeti.unitInterval.cellIdx n (x b), TauCeti.unitInterval.cellIdx_lt hn (x b)⟩,
        fun a b ↦ propext (not_congr (G.adj_comm _ _))⟩
    classical
    have hfac : ∀ e : Sym2 V,
        edgeFactor (finiteGraphGraphon G).compl x e = if p e then 1 else 0 := by
      intro e
      induction e using Sym2.ind with
      | _ a b =>
        rw [edgeFactor_mk, hcompl_val]
        by_cases h : G.Adj
            ⟨TauCeti.unitInterval.cellIdx n (x a), TauCeti.unitInterval.cellIdx_lt hn (x a)⟩
            ⟨TauCeti.unitInterval.cellIdx n (x b), TauCeti.unitInterval.cellIdx_lt hn (x b)⟩
        · simp [p, h]
        · simp [p, h]
    have hp_iff : (∀ e ∈ H.edgeFinset, p e) ↔
        ∀ a b, H.Adj a b →
          ¬ G.Adj ⟨TauCeti.unitInterval.cellIdx n (x a), TauCeti.unitInterval.cellIdx_lt hn (x a)⟩
            ⟨TauCeti.unitInterval.cellIdx n (x b), TauCeti.unitInterval.cellIdx_lt hn (x b)⟩ := by
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.forall, p, Sym2.lift_mk]
    rw [Finset.prod_congr rfl fun e _ ↦ hfac e, Finset.prod_boole]
    by_cases h : ∀ a b, H.Adj a b →
        ¬ G.Adj ⟨TauCeti.unitInterval.cellIdx n (x a), TauCeti.unitInterval.cellIdx_lt hn (x a)⟩
          ⟨TauCeti.unitInterval.cellIdx n (x b), TauCeti.unitInterval.cellIdx_lt hn (x b)⟩
    · rw [ite_eq_left (hp_iff.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun hp ↦ h (hp_iff.1 hp)), ite_eq_right h]
  have : NeZero n := ⟨hn.ne'⟩
  let f : (V → Fin n) → ℝ := fun ψ ↦
    by classical exact if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then 1 else 0
  have hf_cell : ∀ x : V → I,
      ∏ e ∈ H.edgeFinset, edgeFactor (finiteGraphGraphon G).compl x e =
        f (fun v ↦ TauCeti.unitInterval.cellFin n (x v)) := by
    intro x
    rw [hprod x]
    dsimp only [f]
    refine if_congr (forall₂_congr fun a b ↦ imp_congr_right fun _ ↦ ?_) rfl rfl
    have hcell (v : V) :
        (⟨TauCeti.unitInterval.cellIdx n (x v), TauCeti.unitInterval.cellIdx_lt hn (x v)⟩ :
          Fin n) = TauCeti.unitInterval.cellFin n (x v) :=
      Fin.ext (TauCeti.unitInterval.coe_cellFin (x v)).symm
    rw [hcell a, hcell b]
  rw [homDensity_def, integral_congr_ae (ae_of_all _ hf_cell),
    TauCeti.unitInterval.integral_pi_comp_cellFin_eq_inv_smul_sum (V := V) f,
    smul_eq_mul, inv_mul_eq_div]
  congr 1
  exact Finset.sum_congr (by ext ψ; simp) fun _ _ ↦ rfl

private theorem card_not_injective_fun_fin_le [DecidableEq V] (n : ℕ) :
    (Finset.univ.filter fun ψ : V → Fin n ↦ ¬ Function.Injective ψ).card ≤
      (Fintype.card V).choose 2 * n ^ (Fintype.card V - 1) := by
  let pairs := (Finset.univ : Finset V).powersetCard 2
  have hsub : Finset.univ.filter (fun ψ : V → Fin n ↦ ¬ Function.Injective ψ) ⊆
      pairs.biUnion fun s ↦
        Finset.univ.filter fun ψ : V → Fin n ↦ ∀ a ∈ s, ∀ b ∈ s, ψ a = ψ b := by
    intro ψ hψ
    have hni : ¬ Function.Injective ψ := (Finset.mem_filter.mp hψ).2
    rw [Function.Injective] at hni
    push Not at hni
    rcases hni with ⟨a, b, hab_eq, hab_ne⟩
    refine Finset.mem_biUnion.mpr ⟨{a, b}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hab_ne⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x hx y hy ↦ ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hab_eq]
  have hpair_card : ∀ s ∈ pairs,
      (Finset.univ.filter fun ψ : V → Fin n ↦ ∀ a ∈ s, ∀ b ∈ s, ψ a = ψ b).card ≤
        n ^ (Fintype.card V - 1) := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    let rest := {v : V // v ≠ b}
    have hcard_rest : Fintype.card rest = Fintype.card V - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hinj_rest : Function.Injective
        (fun ψ : {ψ : V → Fin n // ∀ x ∈ ({a, b} : Finset V),
            ∀ y ∈ ({a, b} : Finset V), ψ x = ψ y} ↦
          fun v : rest ↦ ψ.val v.val) := by
      intro ψ₁ ψ₂ h
      refine Subtype.ext (funext fun v ↦ ?_)
      by_cases hvb : v = b
      · have h1 := ψ₁.property b (by simp) a (by simp)
        have h2 := ψ₂.property b (by simp) a (by simp)
        have ha : ψ₁.val a = ψ₂.val a := congrFun h ⟨a, hab⟩
        rw [hvb, h1, h2, ha]
      · exact congrFun h ⟨v, hvb⟩
    calc (Finset.univ.filter fun ψ : V → Fin n ↦
            ∀ x ∈ ({a, b} : Finset V), ∀ y ∈ ({a, b} : Finset V), ψ x = ψ y).card
        = Fintype.card {ψ : V → Fin n // ∀ x ∈ ({a, b} : Finset V),
            ∀ y ∈ ({a, b} : Finset V), ψ x = ψ y} := (Fintype.card_subtype _).symm
      _ ≤ Fintype.card (rest → Fin n) := Fintype.card_le_of_injective _ hinj_rest
      _ = n ^ (Fintype.card V - 1) := by
        rw [Fintype.card_fun, Fintype.card_fin, hcard_rest]
  calc (Finset.univ.filter fun ψ : V → Fin n ↦ ¬ Function.Injective ψ).card
      ≤ (pairs.biUnion fun s ↦
          Finset.univ.filter fun ψ : V → Fin n ↦ ∀ a ∈ s, ∀ b ∈ s, ψ a = ψ b).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ pairs,
          (Finset.univ.filter fun ψ : V → Fin n ↦ ∀ a ∈ s, ∀ b ∈ s, ψ a = ψ b).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ pairs, n ^ (Fintype.card V - 1) := Finset.sum_le_sum hpair_card
    _ = (Fintype.card V).choose 2 * n ^ (Fintype.card V - 1) := by
        simp [pairs]

/-- The complement `(finiteGraphGraphon G).compl` of the step graphon of `G` on `Fin n` differs
from `finiteGraphGraphon Gᶜ` only on the diagonal cells, so their homomorphism densities satisfy
`0 ≤ t(H, W_Gᶜ) - t(H, Gᶜ) ≤ C(|V(H)|, 2) / n`. -/
theorem homDensity_finiteGraphGraphon_compl_sub_homDensityFin_compl_le
    (H : SimpleGraph V) [DecidableRel H.Adj] {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    0 ≤ homDensity H (finiteGraphGraphon G).compl - homDensityFin H Gᶜ ∧
      homDensity H (finiteGraphGraphon G).compl - homDensityFin H Gᶜ ≤
        ((Fintype.card V).choose 2 : ℝ) / n := by
  classical
  have hint_compl := homDensity_finiteGraphGraphon_compl_eq_sum H hn G
  have hint_fin : homDensityFin H Gᶜ =
      (∑ ψ : V → Fin n, if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) /
        (n : ℝ) ^ Fintype.card V := by
    rw [homDensityFin_def, Fintype.card_fin, H.card_hom_eq_card_adjPreservingMaps Gᶜ,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]
  have hdiff : homDensity H (finiteGraphGraphon G).compl - homDensityFin H Gᶜ =
      (∑ ψ : V → Fin n,
          ((if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) -
            (if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0))) /
        (n : ℝ) ^ Fintype.card V := by
    rw [hint_compl, hint_fin, ← sub_div, ← Finset.sum_sub_distrib]
  have hterm_nonneg : ∀ ψ : V → Fin n,
      0 ≤ (if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) -
          (if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) := by
    intro ψ
    by_cases h1 : ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b)
    · have h2 : ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) := fun a b hab ↦ (h1 a b hab).2
      rw [ite_eq_left h2, ite_eq_left h1, sub_self]
    · rw [ite_eq_right h1, sub_zero]
      split_ifs <;> norm_num
  have hterm_le : ∀ ψ : V → Fin n,
      (if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) -
          (if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) ≤
        if ¬ Function.Injective ψ then (1 : ℝ) else 0 := by
    intro ψ
    by_cases hinj : Function.Injective ψ
    · have hequiv : (∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b)) ↔
          (∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b)) :=
        ⟨fun h a b hab ↦ ⟨hinj.ne hab.ne, h a b hab⟩, fun h a b hab ↦ (h a b hab).2⟩
      simp [hinj, hequiv]
    · simp only [hinj, not_false_eq_true, ↓reduceIte]
      split_ifs <;> norm_num
  constructor
  · rw [hdiff]
    exact div_nonneg (Finset.sum_nonneg fun ψ _ ↦ hterm_nonneg ψ) (by positivity)
  · rw [hdiff]
    have hsum_le :
        (∑ ψ : V → Fin n,
          ((if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) -
            (if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0))) ≤
          ∑ ψ : V → Fin n, if ¬ Function.Injective ψ then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun ψ _ ↦ hterm_le ψ
    have hnoninj_le :
        (∑ ψ : V → Fin n, if ¬ Function.Injective ψ then (1 : ℝ) else 0) ≤
          ((Fintype.card V).choose 2 : ℝ) * (n : ℝ) ^ (Fintype.card V - 1) := by
      rw [Finset.sum_boole]
      exact_mod_cast card_not_injective_fun_fin_le (V := V) n
    by_cases hV : Fintype.card V = 0
    · have hzero : (Fintype.card V).choose 2 = 0 := by simp [hV]
      rw [hzero] at hnoninj_le ⊢
      have hle0 : (∑ ψ : V → Fin n,
          ((if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) -
            (if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0))) ≤ 0 := by
        simpa using hsum_le.trans hnoninj_le
      have hdiv0 := div_le_div_of_nonneg_right hle0
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ Fintype.card V)
      simpa using hdiv0
    · have hVpos : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero hV
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn
      calc (∑ ψ : V → Fin n,
              ((if ∀ a b, H.Adj a b → ¬ G.Adj (ψ a) (ψ b) then (1 : ℝ) else 0) -
                (if ∀ a b, H.Adj a b → Gᶜ.Adj (ψ a) (ψ b) then (1 : ℝ) else 0))) /
            (n : ℝ) ^ Fintype.card V
          ≤ (((Fintype.card V).choose 2 : ℝ) * (n : ℝ) ^ (Fintype.card V - 1)) /
              (n : ℝ) ^ Fintype.card V :=
            div_le_div_of_nonneg_right (hsum_le.trans hnoninj_le) (by positivity)
        _ = ((Fintype.card V).choose 2 : ℝ) / n := by
            have hpow : (n : ℝ) ^ Fintype.card V = (n : ℝ) ^ (Fintype.card V - 1) * (n : ℝ) := by
              rw [← pow_succ, Nat.sub_add_cancel hVpos]
            rw [hpow]
            field_simp [hnR.ne']

end ComplementStepCloseness

end DenseGraphLimits

end TauCeti

/-! ### 5. Common graphs and equivalent characterizations -/

namespace SimpleGraph

section CommonDef

variable {V : Type*} [Fintype V]

/-- A finite simple graph `H` is **common** if its Ramsey multiplicity constant attains the random
two-coloring value `C(H) = 2 ^ (1 - |E(H)|)`. -/
def IsCommon (H : SimpleGraph V) : Prop := by
  classical
  exact H.ramseyMultiplicityConst = (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ))

/-- Definitional unfolding of `SimpleGraph.IsCommon` in terms of `ramseyMultiplicityConst`. -/
theorem isCommon_def (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.IsCommon = (H.ramseyMultiplicityConst = (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ))) := by
  have hcard : ∀ (inst₁ inst₂ : Fintype H.edgeSet),
      (@SimpleGraph.edgeFinset V H inst₁).card = (@SimpleGraph.edgeFinset V H inst₂).card := by
    intro inst₁ inst₂
    congr 1
    ext e
    simp
  rw [IsCommon]
  congr 2
  exact congrArg (fun k : ℕ ↦ (1 : ℤ) - (k : ℤ)) (hcard _ _)

/-- Characterization of `SimpleGraph.IsCommon` with an explicit decidable adjacency instance. -/
@[simp, grind =]
theorem isCommon_iff (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.IsCommon ↔ H.ramseyMultiplicityConst = (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) := by
  rw [isCommon_def]

/-- Commonality is invariant under graph isomorphism. -/
theorem isCommon_congr {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (φ : H₁ ≃g H₂) :
    H₁.IsCommon ↔ H₂.IsCommon := by
  classical
  rw [isCommon_iff, isCommon_iff, ramseyMultiplicityConst_congr φ]
  have hedge : H₁.edgeFinset.card = H₂.edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, ← SimpleGraph.card_edgeSet]
    exact Fintype.card_congr φ.mapEdgeSet
  rw [hedge]

end CommonDef

end SimpleGraph

namespace TauCeti

namespace DenseGraphLimits

section CommonCharacterization

variable {V : Type*} [Fintype V]

/-- If `2 ^ (1 - |E(H)|) ≤ t(H, W) + t(H, Wᶜ)` holds for every graphon `W` on `(I, volume)`,
then `H` is common. -/
theorem isCommon_of_forall_homDensity_add_compl_unitInterval
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (h : ∀ W : Graphon I (volume : Measure I),
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) ≤ homDensity H W + homDensity H W.compl) :
    H.IsCommon := by
  rw [SimpleGraph.isCommon_iff]
  refine le_antisymm (ramseyMultiplicityConst_le H) ?_
  have hlower : ∀ n : ℕ, Fintype.card V ≤ n → 0 < n →
      (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) - 3 * (((Fintype.card V).choose 2 : ℝ) / n) ≤
        (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) := by
    intro n _hn hn0
    obtain ⟨G, hG⟩ := SimpleGraph.exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity H n
    have hW := h (finiteGraphGraphon G)
    rw [homDensity_finiteGraphGraphon H hn0 G] at hW
    have hcompl_close :=
      (homDensity_finiteGraphGraphon_compl_sub_homDensityFin_compl_le H hn0 G).2
    have hclose1 := homDensityFin_sub_injHomDensity_le H G
    have hclose2 := homDensityFin_sub_injHomDensity_le H Gᶜ
    simp only [Fintype.card_fin] at hclose1 hclose2
    have hle1 : homDensityFin H G - injHomDensity H G ≤ ((Fintype.card V).choose 2 : ℝ) / n :=
      (le_abs_self _).trans hclose1
    have hle2 : homDensityFin H Gᶜ - injHomDensity H Gᶜ ≤ ((Fintype.card V).choose 2 : ℝ) / n :=
      (le_abs_self _).trans hclose2
    have hinj_sum : injHomDensity H G + injHomDensity H Gᶜ =
        (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) := by
      rw [injHomDensity_eq_labelledCopyCount_div, injHomDensity_eq_labelledCopyCount_div,
        Fintype.card_fin, ← add_div, ← Nat.cast_add,
        ← SimpleGraph.monochromaticLabelledCopyCount_def, hG]
    linarith
  have hlim : Tendsto
      (fun n : ℕ ↦
        (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) - 3 * (((Fintype.card V).choose 2 : ℝ) / n))
      atTop (𝓝 ((2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)))) := by
    have hdiv : Tendsto (fun n : ℕ ↦ ((Fintype.card V).choose 2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)))).sub
      (tendsto_const_nhds.mul hdiv)
  refine le_of_tendsto_of_tendsto hlim
    (SimpleGraph.tendsto_ramseyMultiplicity_div_descFactorial H) ?_
  filter_upwards [eventually_ge_atTop (max (Fintype.card V) 1)] with n hn
  exact hlower n ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)

/-- **Graphon characterization of commonality** on `(I, volume)`: `H` is common if and only if
`2 ^ (1 - |E(H)|) ≤ t(H, W) + t(H, Wᶜ)` for every graphon `W` on `([0, 1], volume)`. -/
theorem isCommon_iff_forall_homDensity_add_compl_unitInterval
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.IsCommon ↔
      ∀ W : Graphon I (volume : Measure I),
        (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) ≤ homDensity H W + homDensity H W.compl := by
  refine ⟨fun hH W ↦ ?_, isCommon_of_forall_homDensity_add_compl_unitInterval H⟩
  rw [← (SimpleGraph.isCommon_iff H).mp hH]
  exact ramseyMultiplicityConst_le_homDensity_add_compl H W

end CommonCharacterization

end DenseGraphLimits

end TauCeti

/-- Every common graph satisfies `2 ^ (1 - |E(H)|) ≤ t(H, W) + t(H, Wᶜ)` for every graphon `W` on
an arbitrary probability space `(Ω, μ)`. -/
theorem SimpleGraph.IsCommon.two_pow_le_homDensity_add_compl
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hH : H.IsCommon) (W : TauCeti.DenseGraphLimits.Graphon Ω μ) :
    (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) ≤
      TauCeti.DenseGraphLimits.homDensity H W +
        TauCeti.DenseGraphLimits.homDensity H W.compl := by
  rw [← (SimpleGraph.isCommon_iff H).mp hH]
  exact TauCeti.DenseGraphLimits.ramseyMultiplicityConst_le_homDensity_add_compl H W

namespace TauCeti

namespace DenseGraphLimits

section CommonTFAE

variable {V : Type*} [Fintype V]

/-- **Three-way equivalence for commonality**: for a finite simple graph `H`, the following are
equivalent:
1. `H.IsCommon`;
2. `2 ^ (1 - |E(H)|) ≤ t(H, W) + t(H, Wᶜ)` for every graphon `W` on `(I, volume)`;
3. for every `ε > 0`, there exists `N` such that for all `n ≥ N` and every
   `G : SimpleGraph (Fin n)`,
   `2 ^ (1 - |E(H)|) - ε ≤ homDensityFin H G + homDensityFin H Gᶜ`. -/
theorem isCommon_tfae (H : SimpleGraph V) [DecidableRel H.Adj] :
    List.TFAE [
      H.IsCommon,
      ∀ W : Graphon I (volume : Measure I),
        (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) ≤ homDensity H W + homDensity H W.compl,
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ G : SimpleGraph (Fin n),
        (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) - ε ≤ homDensityFin H G + homDensityFin H Gᶜ
    ] := by
  tfae_have 1 ↔ 2 := isCommon_iff_forall_homDensity_add_compl_unitInterval H
  tfae_have 1 → 3 := by
    intro hH ε hε
    have htend := SimpleGraph.tendsto_ramseyMultiplicity_div_descFactorial H
    rw [(SimpleGraph.isCommon_iff H).mp hH] at htend
    have h1 := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
    rcases h1 with ⟨N₁, hN₁⟩
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * ((Fintype.card V).choose 2 : ℝ) / ε)
    refine ⟨max (max N₁ N₂) 1, fun n hn G ↦ ?_⟩
    have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
    have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
    have hn0 : 0 < n := (le_max_right _ _).trans hn
    have hdist := hN₁ n hn1
    rw [Real.dist_eq, abs_lt] at hdist
    have hclose1 := homDensityFin_sub_injHomDensity_le H G
    have hclose2 := homDensityFin_sub_injHomDensity_le H Gᶜ
    simp only [Fintype.card_fin] at hclose1 hclose2
    have hge1 :
        injHomDensity H G - ((Fintype.card V).choose 2 : ℝ) / n ≤ homDensityFin H G := by
      have := (neg_le_abs _).trans hclose1
      linarith
    have hge2 :
        injHomDensity H Gᶜ - ((Fintype.card V).choose 2 : ℝ) / n ≤ homDensityFin H Gᶜ := by
      have := (neg_le_abs _).trans hclose2
      linarith
    have hM : (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) ≤
        injHomDensity H G + injHomDensity H Gᶜ := by
      rw [injHomDensity_eq_labelledCopyCount_div, injHomDensity_eq_labelledCopyCount_div,
        Fintype.card_fin, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hle := H.ramseyMultiplicity_le G
      rw [SimpleGraph.monochromaticLabelledCopyCount_def] at hle
      exact_mod_cast hle
    have hsmall : 2 * (((Fintype.card V).choose 2 : ℝ) / n) ≤ ε / 2 := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
      have hlt : 4 * ((Fintype.card V).choose 2 : ℝ) / ε < (n : ℝ) :=
        hN₂.trans_le (by exact_mod_cast hn2)
      rw [div_lt_iff₀ hε] at hlt
      rw [← mul_div_assoc, div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  tfae_have 3 → 1 := by
    intro hfin
    rw [SimpleGraph.isCommon_iff]
    refine le_antisymm (ramseyMultiplicityConst_le H) ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := hfin (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * ((Fintype.card V).choose 2 : ℝ) / ε)
    have hge : ∀ n ≥ max (max N₁ N₂) (max (Fintype.card V) 1),
        (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) - ε ≤
          (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) := by
      intro n hn
      have hn1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
      have hn2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
      have hn0 : 0 < n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
      obtain ⟨G, hG⟩ :=
        SimpleGraph.exists_monochromaticLabelledCopyCount_eq_ramseyMultiplicity H n
      have hG_bound := hN₁ n hn1 G
      have hclose1 := homDensityFin_sub_injHomDensity_le H G
      have hclose2 := homDensityFin_sub_injHomDensity_le H Gᶜ
      simp only [Fintype.card_fin] at hclose1 hclose2
      have hle1 : homDensityFin H G - injHomDensity H G ≤ ((Fintype.card V).choose 2 : ℝ) / n :=
        (le_abs_self _).trans hclose1
      have hle2 : homDensityFin H Gᶜ - injHomDensity H Gᶜ ≤ ((Fintype.card V).choose 2 : ℝ) / n :=
        (le_abs_self _).trans hclose2
      have hinj_sum : injHomDensity H G + injHomDensity H Gᶜ =
          (H.ramseyMultiplicity n : ℝ) / (n.descFactorial (Fintype.card V) : ℝ) := by
        rw [injHomDensity_eq_labelledCopyCount_div, injHomDensity_eq_labelledCopyCount_div,
          Fintype.card_fin, ← add_div, ← Nat.cast_add,
          ← SimpleGraph.monochromaticLabelledCopyCount_def, hG]
      have hsmall : 2 * (((Fintype.card V).choose 2 : ℝ) / n) ≤ ε / 2 := by
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
        have hlt : 4 * ((Fintype.card V).choose 2 : ℝ) / ε < (n : ℝ) :=
          hN₂.trans_le (by exact_mod_cast hn2)
        rw [div_lt_iff₀ hε] at hlt
        rw [← mul_div_assoc, div_le_div_iff₀ hnR (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith
    have hlim := ge_of_tendsto (SimpleGraph.tendsto_ramseyMultiplicity_div_descFactorial H)
      (by
        filter_upwards [eventually_ge_atTop (max (max N₁ N₂) (max (Fintype.card V) 1))] with n hn
        exact hge n hn)
    linarith
  tfae_finish

end CommonTFAE

end DenseGraphLimits

end TauCeti

/-! ### 6. Positive and negative commonality witnesses -/

namespace SimpleGraph

section Witnesses

/-- Every edgeless graph `⊥ : SimpleGraph V` is common: its Ramsey multiplicity constant equals
`2 = 2 ^ (1 - 0)`. -/
theorem isCommon_bot {V : Type*} [Fintype V] : (⊥ : SimpleGraph V).IsCommon := by
  refine TauCeti.DenseGraphLimits.isCommon_of_forall_homDensity_add_compl_unitInterval
    (⊥ : SimpleGraph V) fun W ↦ ?_
  rw [TauCeti.DenseGraphLimits.homDensity_bot, TauCeti.DenseGraphLimits.homDensity_bot]
  have hcard : ∀ inst : Fintype (⊥ : SimpleGraph V).edgeSet,
      (@SimpleGraph.edgeFinset V ⊥ inst).card = 0 := by
    intro inst
    exact Finset.card_eq_zero.mpr (by ext e; simp)
  rw [hcard]
  norm_num

/-- **Goodman's theorem**: the triangle `K₃ = (⊤ : SimpleGraph (Fin 3))` is common. -/
theorem isCommon_top_fin_three : (⊤ : SimpleGraph (Fin 3)).IsCommon := by
  refine TauCeti.DenseGraphLimits.isCommon_of_forall_homDensity_add_compl_unitInterval
    (⊤ : SimpleGraph (Fin 3)) fun W ↦ ?_
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hcard]
  have hpow : (2 : ℝ) ^ (1 - ((3 : ℕ) : ℤ)) = 1 / 4 := by norm_num
  rw [hpow]
  exact TauCeti.DenseGraphLimits.one_fourth_le_homDensity_top_fin_three_add_compl W

/-- Adjacency predicate for the triangle on `{0, 1, 2}` with pendant edge `{0, 3}`. -/
private def triangleWithPendantAdj (u v : Fin 4) : Prop :=
  (u ≠ v) ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))

private instance instDecidableRelTriangleWithPendantAdjAux :
    DecidableRel triangleWithPendantAdj :=
  fun u v ↦ by
    unfold triangleWithPendantAdj
    infer_instance

/-- The triangle on `{0, 1, 2}` with a pendant edge `{0, 3}`, a 4-vertex, 4-edge graph which is
uncommon (Sidorenko, 1989). -/
def triangleWithPendant : SimpleGraph (Fin 4) where
  Adj := triangleWithPendantAdj
  symm := ⟨fun u v h ↦ ⟨h.1.symm, by
    rcases h.2 with ⟨hu, hv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- Evaluation of adjacency in `triangleWithPendant`. -/
@[simp, grind =]
theorem triangleWithPendant_adj (u v : Fin 4) :
    triangleWithPendant.Adj u v ↔
      (u ≠ v) ∧ ((u.val < 3 ∧ v.val < 3) ∨ (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) :=
  Iff.rfl

/-- Decidability of adjacency for `triangleWithPendant`. -/
instance instDecidableRelTriangleWithPendantAdj : DecidableRel triangleWithPendant.Adj :=
  fun u v ↦ decidable_of_iff' _ (triangleWithPendant_adj u v)

private theorem triangleWithPendant_edgeFinset :
    triangleWithPendant.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(0, 3)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    fin_cases u <;> fin_cases v <;> simp [mem_edgeFinset, triangleWithPendant_adj]

private theorem triangleWithPendant_edgeFinset_card :
    triangleWithPendant.edgeFinset.card = 4 := by
  rw [triangleWithPendant_edgeFinset]
  decide

private def sidorenkoMatrix : Fin 2 → Fin 2 → Set.Icc (0 : ℝ) 1 :=
  fun i j ↦ if i = j then ⟨9 / 10, by norm_num, by norm_num⟩ else ⟨0, by norm_num, by norm_num⟩

private theorem sidorenkoMatrix_symm (i j : Fin 2) :
    sidorenkoMatrix i j = sidorenkoMatrix j i := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem integral_pi_uniformOn_fin_two (f : (Fin 4 → Fin 2) → ℝ) :
    ∫ x : Fin 4 → Fin 2, f x
        ∂(Measure.pi fun _ : Fin 4 ↦ (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))) =
      (∑ x : Fin 4 → Fin 2, f x) / 16 := by
  rw [integral_fintype Integrable.of_finite]
  have hsingle : ∀ x : Fin 4 → Fin 2,
      (Measure.pi fun _ : Fin 4 ↦
        (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2))).real {x} = 1 / 16 := by
    intro x
    have hset : ({x} : Set (Fin 4 → Fin 2)) =
        Set.univ.pi fun i : Fin 4 ↦ ({x i} : Set (Fin 2)) := by
      ext y
      simp [funext_iff]
    rw [measureReal_def, hset, Measure.pi_pi]
    have hfac : ∀ i : Fin 4,
        (uniformOn (Set.univ : Set (Fin 2)) : Measure (Fin 2)) {x i} = (2 : ENNReal)⁻¹ := by
      intro i
      rw [uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
      norm_num
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num [ENNReal.toReal_pow]
  simp_rw [hsingle, smul_eq_mul, one_div, ← Finset.mul_sum, inv_mul_eq_div]

private theorem homDensity_triangleWithPendant_sidorenko :
    TauCeti.DenseGraphLimits.homDensity triangleWithPendant
        (TauCeti.DenseGraphLimits.Graphon.ofMatrix
          (uniformOn (Set.univ : Set (Fin 2))) sidorenkoMatrix sidorenkoMatrix_symm) +
      TauCeti.DenseGraphLimits.homDensity triangleWithPendant
        (TauCeti.DenseGraphLimits.Graphon.ofMatrix
          (uniformOn (Set.univ : Set (Fin 2))) sidorenkoMatrix sidorenkoMatrix_symm).compl =
      617 / 5000 := by
  let W := TauCeti.DenseGraphLimits.Graphon.ofMatrix
    (uniformOn (Set.univ : Set (Fin 2))) sidorenkoMatrix sidorenkoMatrix_symm
  have hmem1 :
      s((0 : Fin 4), 1) ∉ ({s((0 : Fin 4), 2), s(1, 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
    decide
  have hmem2 : s((0 : Fin 4), 2) ∉ ({s((1 : Fin 4), 2), s(0, 3)} : Finset (Sym2 (Fin 4))) := by
    decide
  have hmem3 : s((1 : Fin 4), 2) ∉ ({s((0 : Fin 4), 3)} : Finset (Sym2 (Fin 4))) := by
    decide
  have hW : ∀ x : Fin 4 → Fin 2,
      ∏ e ∈ triangleWithPendant.edgeFinset, TauCeti.DenseGraphLimits.edgeFactor W x e =
        W (x 0) (x 1) * (W (x 0) (x 2) * (W (x 1) (x 2) * W (x 0) (x 3))) := by
    intro x
    rw [triangleWithPendant_edgeFinset, Finset.prod_insert hmem1, Finset.prod_insert hmem2,
      Finset.prod_insert hmem3, Finset.prod_singleton]
    simp only [TauCeti.DenseGraphLimits.edgeFactor_mk]
  have hWc : ∀ x : Fin 4 → Fin 2,
      ∏ e ∈ triangleWithPendant.edgeFinset, TauCeti.DenseGraphLimits.edgeFactor W.compl x e =
        (1 - W (x 0) (x 1)) * ((1 - W (x 0) (x 2)) *
          ((1 - W (x 1) (x 2)) * (1 - W (x 0) (x 3)))) := by
    intro x
    rw [triangleWithPendant_edgeFinset, Finset.prod_insert hmem1, Finset.prod_insert hmem2,
      Finset.prod_insert hmem3, Finset.prod_singleton]
    simp only [TauCeti.DenseGraphLimits.edgeFactor_mk,
      TauCeti.DenseGraphLimits.Graphon.compl_apply]
  have hsum_eq : ∀ g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      ∑ x : Fin 4 → Fin 2, g (x 0) (x 1) (x 2) (x 3) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, g a b c d := by
    intro g
    let e : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
      { toFun := fun x ↦ (x 0, x 1, x 2, x 3)
        invFun := fun ⟨a, b, c, d⟩ i ↦
          match i with
          | ⟨0, _⟩ => a
          | ⟨1, _⟩ => b
          | ⟨2, _⟩ => c
          | ⟨3, _⟩ => d
        left_inv := fun x ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨a, b, c, d⟩ ↦ rfl }
    have hstep : ∑ x : Fin 4 → Fin 2, g (x 0) (x 1) (x 2) (x 3) =
        ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2, g p.1 p.2.1 p.2.2.1 p.2.2.2 :=
      Fintype.sum_equiv e (fun x ↦ g (x 0) (x 1) (x 2) (x 3))
        (fun p ↦ g p.1 p.2.1 p.2.2.1 p.2.2.2) (fun _ ↦ rfl)
    rw [hstep]
    simp_rw [Fintype.sum_prod_type]
  rw [TauCeti.DenseGraphLimits.homDensity_def, TauCeti.DenseGraphLimits.homDensity_def,
    integral_congr_ae (ae_of_all _ hW), integral_congr_ae (ae_of_all _ hWc),
    integral_pi_uniformOn_fin_two, integral_pi_uniformOn_fin_two,
    hsum_eq (fun a b c d ↦ W a b * (W a c * (W b c * W a d))),
    hsum_eq (fun a b c d ↦ (1 - W a b) * ((1 - W a c) * ((1 - W b c) * (1 - W a d))))]
  simp only [Fin.sum_univ_two, W, TauCeti.DenseGraphLimits.Graphon.ofMatrix_apply,
    sidorenkoMatrix]
  norm_num

/-- **Sidorenko's uncommonness witness (1989)**: the triangle with a pendant edge is not common,
since the symmetric 2-block graphon with diagonal density `9 / 10` and off-diagonal density `0`
achieves `t(H, W) + t(H, Wᶜ) = 617 / 5000 < 1 / 8 = 2 ^ (1 - 4)`. -/
theorem not_isCommon_triangleWithPendant : ¬ triangleWithPendant.IsCommon := by
  intro hcommon
  have hle := hcommon.two_pow_le_homDensity_add_compl
    (TauCeti.DenseGraphLimits.Graphon.ofMatrix
      (uniformOn (Set.univ : Set (Fin 2))) sidorenkoMatrix sidorenkoMatrix_symm)
  rw [triangleWithPendant_edgeFinset_card, homDensity_triangleWithPendant_sidorenko] at hle
  norm_num at hle

/-- There exists a common graph on a nontrivial vertex set (for example, `K₃`). -/
theorem exists_isCommon : ∃ H : SimpleGraph (Fin 3), H.IsCommon :=
  ⟨⊤, isCommon_top_fin_three⟩

/-- There exists a non-common graph on a nontrivial vertex set (for example, the triangle with a
pendant edge on `Fin 4`). -/
theorem exists_not_isCommon : ∃ H : SimpleGraph (Fin 4), ¬ H.IsCommon :=
  ⟨triangleWithPendant, not_isCommon_triangleWithPendant⟩

end Witnesses

end SimpleGraph
