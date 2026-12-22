module

public import PaperLib.Analysis.Pseudodifferential.UniformSharpBounds
public import PaperLib.Analysis.Pseudodifferential.UniformAdjointBounds
public import PaperLib.Analysis.PseudodifferentialHyperbolic.SobolevOperators
public import PaperLib.Analysis.PseudodifferentialHyperbolic.TimeDependentSymbols
public import PaperLib.Analysis.PseudodifferentialHyperbolic.UniformSharp

import PaperLib.Analysis.Pseudodifferential.UniformSharpSlice

/-!
# General-Order Sobolev Composition, Bessel Conjugation, and Quantitative Operator Bounds

This module extends the uniform Kohn–Nirenberg Sobolev calculus on `CoordinateSpace n` (`ℝⁿ`)
to general-order composition, Bessel-potential conjugation, quantitative operator-norm bounds on
`H^s(ℝⁿ, V) →L[ℂ] H^{s - m}(ℝⁿ, V)`, and operator-norm continuity of time-dependent uniform
symbol families:

1. **General Sobolev composition**:
   `PaperLib.PseudodifferentialHyperbolic.toDistr_sobolevMap_comp_sobolevMap` identifies
   `sobolevMap (s - m) a ∘ sobolevMap s b` with `sobolevMap s (a #_u b)` as tempered
   distributions.
2. **Bessel-potential conjugation**:
   `PaperLib.PseudodifferentialHyperbolic.isSpatialConst_besselPotential`,
   `PaperLib.PseudodifferentialHyperbolic.besselShiftCLM_eq_sobolevMap`,
   `PaperLib.PseudodifferentialHyperbolic.besselConjSymbol`, and
   `PaperLib.PseudodifferentialHyperbolic.toDistr_besselShiftCLM_sobolevMap` represent the
   conjugated operator `Λ^{r₁} Op(a) Λ^{-r₂}` by the uniform symbol `besselConjSymbol r₁ r₂ a ha`.
3. **Quantitative general-order operator bounds and continuity**:
   `PaperLib.PseudodifferentialHyperbolic.exists_norm_sobolevMap_le`,
   `PaperLib.PseudodifferentialHyperbolic.ContinuousOnUniform.continuousOn_sobolevMap_general`, and
   `PaperLib.PseudodifferentialHyperbolic.ContinuousOnUniform.exists_norm_sobolevMap_bound_on_Icc`
   lift the `H⁰` Calderón–Vaillancourt bound to every Sobolev order `s` and symbol order `m`,
   and prove operator-norm continuity and compact-interval bounds for `C(S, S^m_{\mathrm{unif}})`
   families without spatial-constancy assumptions.
4. **Scalar Bessel conjugation decomposition**:
   `PaperLib.PseudodifferentialHyperbolic.besselConjRemainder`,
   `PaperLib.PseudodifferentialHyperbolic.coefficient_besselConjSymbol_eq_add_remainder`, and
   `PaperLib.PseudodifferentialHyperbolic.toDistr_besselShiftCLM_sobolevMap_same_order` split
   `Λ^r Op(a) Λ^{-r}` for scalar symbols `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))` into `Op(a)` plus
   an order-`(m - 1)` uniform remainder.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Real FourierTransform Finset Topology Set
open scoped ENNReal SchwartzMap BesselPotentialSpace RealInnerProductSpace InnerProductSpace

namespace PaperLib.PseudodifferentialHyperbolic

open TauCeti _root_.PseudodifferentialHyperbolic

/-! ### General composition of `sobolevMap` via `Symbol.uniformSharp` -/

section GeneralComposition

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- **General composition of `sobolevMap` via `Symbol.uniformSharp`**: for arbitrary uniform
symbols `a ∈ S^{m'}_{\mathrm{unif}}` and `b ∈ S^m_{\mathrm{unif}}`, the distributional
composition `Op(a) (Op(b) u)` on `H^s(ℝⁿ, V)` coincides with `Op(a #_u b) u`. -/
theorem toDistr_sobolevMap_comp_sobolevMap (s m' m : ℝ)
    (a : Symbol n V V m') (ha : a.IsUniform)
    (b : Symbol n V V m) (hb : b.IsUniform)
    (u : H^{s}(CoordinateSpace n, V)) :
    (sobolevMap (s - m) a ha (sobolevMap s b hb u)).toDistr =
      (sobolevMap s (Symbol.uniformSharp a b hb)
        (ha.uniformSharp hb) u).toDistr := by
  let L₁ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m - m'}(CoordinateSpace n, V) :=
    sobolevMap (s - m) a ha ∘L sobolevMap s b hb
  let L₂ : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - m - m'}(CoordinateSpace n, V) :=
    BesselPotentialSpace.inclusion (by linarith : s - m - m' ≤ s - (m' + m)) ∘L
      sobolevMap s (Symbol.uniformSharp a b hb) (ha.uniformSharp hb)
  have hExt : L₁ = L₂ := by
    refine BesselPotentialSpace.continuousLinearMap_ext (p := 2) ENNReal.ofNat_ne_top fun φ ↦ ?_
    apply BesselPotentialSpace.ext
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion,
      sobolevMap_toBesselPotentialSpaceCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
    ext ψ
    rw [SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure (CoordinateSpace n)),
      SchwartzMap.toTemperedDistributionCLM_apply_apply (volume : Measure (CoordinateSpace n))]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Symbol.quantizeUniformCLM_apply, Symbol.quantizeUniformCLM_apply,
      Symbol.quantizeSchwartzValue_uniformSharp (a := a) hb φ x]
  have hu := congrArg (fun L ↦ (L u).toDistr) hExt
  simpa [L₁, L₂] using hu

end GeneralComposition

/-! ### Bessel-potential spatial constancy, `besselShiftCLM` bridge, and conjugation -/

section BesselPotentialBridge

/-- The Bessel-potential symbol `Symbol.besselPotential r` is spatially constant. -/
theorem isSpatialConst_besselPotential {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (r : ℝ) : IsSpatialConst (Symbol.besselPotential r : Symbol n V V r) :=
  isSpatialConst_iff.mpr fun _ _ ↦ by simp [Symbol.coefficient_besselPotential]

/-- The isometric Bessel shift operator `besselShiftCLM s m` coincides with `sobolevMap` of the
Bessel-potential symbol `Symbol.besselPotential m`. -/
theorem besselShiftCLM_eq_sobolevMap {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V] (s m : ℝ) :
    besselShiftCLM (n := n) (V := V) s m =
      sobolevMap s (Symbol.besselPotential m) (Symbol.isUniform_besselPotential m) :=
  eq_sobolevMap_of_isSobolevExtension (Symbol.isUniform_besselPotential m)
    (isSobolevExtension_besselShiftCLM s m)

end BesselPotentialBridge

section BesselConjSymbol

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The Bessel-conjugated symbol `Λ^{r₁} #_u (a ∘ Λ^{-r₂})` of order `r₁ + (m + (-r₂))`
representing the conjugated operator `Λ^{r₁} Op(a) Λ^{-r₂}`. -/
def besselConjSymbol (r₁ r₂ : ℝ) {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) :
    Symbol n V V (r₁ + (m + (-r₂))) :=
  Symbol.uniformSharp (Symbol.besselPotential r₁)
    (a.comp (Symbol.besselPotential (-r₂)))
    (ha.comp (Symbol.isUniform_besselPotential (-r₂)))

/-- Definitional unfolding of `PaperLib.PseudodifferentialHyperbolic.besselConjSymbol`. -/
theorem besselConjSymbol_def (r₁ r₂ : ℝ) {m : ℝ} (a : Symbol n V V m) (ha : a.IsUniform) :
    besselConjSymbol r₁ r₂ a ha =
      Symbol.uniformSharp (Symbol.besselPotential r₁)
        (a.comp (Symbol.besselPotential (-r₂)))
        (ha.comp (Symbol.isUniform_besselPotential (-r₂))) := by
  rw [besselConjSymbol]

/-- `besselConjSymbol r₁ r₂ a ha` satisfies global uniform symbol estimates. -/
theorem isUniform_besselConjSymbol (r₁ r₂ : ℝ) {m : ℝ} {a : Symbol n V V m} (ha : a.IsUniform) :
    (besselConjSymbol r₁ r₂ a ha).IsUniform :=
  (Symbol.isUniform_besselPotential r₁).uniformSharp _

/-- `ContinuousOnUniform` is preserved by Bessel-potential conjugation `besselConjSymbol`. -/
theorem ContinuousOnUniform.besselConjSymbol [CompleteSpace V] (r₁ r₂ : ℝ) {m : ℝ} {S : Set ℝ}
    {a : ℝ → Symbol n V V m} (ha : ContinuousOnUniform S a) (haU : ∀ t, (a t).IsUniform) :
    ContinuousOnUniform S (fun t ↦
      PaperLib.PseudodifferentialHyperbolic.besselConjSymbol r₁ r₂ (a t) (haU t)) := by
  have heq :
      (fun t ↦ PaperLib.PseudodifferentialHyperbolic.besselConjSymbol r₁ r₂ (a t) (haU t)) =
      fun t ↦ Symbol.uniformSharp (Symbol.besselPotential r₁)
        ((a t).comp (Symbol.besselPotential (-r₂)))
        ((haU t).comp (Symbol.isUniform_besselPotential (-r₂))) :=
    funext fun t ↦ besselConjSymbol_def r₁ r₂ (a t) (haU t)
  rw [heq]
  exact ContinuousOnUniform.uniformSharp
    (continuousOnUniform_const S (Symbol.isUniform_besselPotential r₁))
    (ha.comp (continuousOnUniform_const S (Symbol.isUniform_besselPotential (-r₂))))
    (fun _ ↦ Symbol.isUniform_besselPotential r₁)
    (fun t ↦ (haU t).comp (Symbol.isUniform_besselPotential (-r₂)))

end BesselConjSymbol

section BesselConjAction

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℂ V]

/-- Distributional compatibility of `sobolevMap` with `BesselPotentialSpace.copy`. -/
private lemma toDistr_sobolevMap_copy {s₁ s₂ m : ℝ} (hs : s₁ = s₂)
    (a : Symbol n V V m) (ha : a.IsUniform) (v : H^{s₁}(CoordinateSpace n, V)) :
    (sobolevMap s₂ a ha (v.copy s₂ hs)).toDistr = (sobolevMap s₁ a ha v).toDistr := by
  have hcopy : v.copy s₂ hs = BesselPotentialSpace.inclusion hs.symm.le v := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ hs, BesselPotentialSpace.toDistr_inclusion]
  rw [hcopy]
  have hcomp := congrArg (fun L ↦ (L v).toDistr) (inclusion_comp_sobolevMap hs.symm.le a ha)
  simpa only [ContinuousLinearMap.comp_apply, BesselPotentialSpace.toDistr_inclusion] using
    hcomp.symm

/-- **Distributional representation of Bessel conjugation**: for any uniform symbol
`a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` and `u ∈ H^{s - r₂}(ℝⁿ, V)`,
`Λ^{r₁} Op(a) Λ^{-r₂} u = Op(besselConjSymbol r₁ r₂ a ha) u` in `𝓢'(ℝⁿ, V)`. -/
theorem toDistr_besselShiftCLM_sobolevMap (s r₁ r₂ : ℝ) {m : ℝ}
    (a : Symbol n V V m) (ha : a.IsUniform) (u : H^{s - r₂}(CoordinateSpace n, V)) :
    (besselShiftCLM (s - m) r₁
        (sobolevMap s a ha ((besselShiftCLM (s - r₂) (-r₂) u).copy s (by ring)))).toDistr =
      (sobolevMap (s - r₂) (besselConjSymbol r₁ r₂ a ha)
        (isUniform_besselConjSymbol r₁ r₂ ha) u).toDistr := by
  let v : H^{s - r₂ - (-r₂)}(CoordinateSpace n, V) := besselShiftCLM (s - r₂) (-r₂) u
  have hv_sobolev : v = sobolevMap (s - r₂) (Symbol.besselPotential (-r₂))
      (isSpatialConst_besselPotential (-r₂)).isUniform u := by
    dsimp only [v]
    rw [besselShiftCLM_eq_sobolevMap,
      sobolevMap_congr_proof (s - r₂) (Symbol.besselPotential (-r₂))
        (Symbol.isUniform_besselPotential (-r₂))
        (isSpatialConst_besselPotential (-r₂)).isUniform]
  have hstep1 :
      (sobolevMap s a ha (v.copy s (by ring))).toDistr =
        (sobolevMap (s - r₂) (a.comp (Symbol.besselPotential (-r₂)))
          (ha.comp (Symbol.isUniform_besselPotential (-r₂))) u).toDistr := by
    rw [toDistr_sobolevMap_copy (by ring) a ha v, hv_sobolev,
      toDistr_sobolevMap_comp_of_isSpatialConst (s - r₂) a ha (Symbol.besselPotential (-r₂))
        (isSpatialConst_besselPotential (-r₂)) u,
      sobolevMap_congr_proof (s - r₂) (a.comp (Symbol.besselPotential (-r₂)))
        (ha.comp (isSpatialConst_besselPotential (-r₂)).isUniform)
        (ha.comp (Symbol.isUniform_besselPotential (-r₂)))]
  rw [toDistr_besselShiftCLM, hstep1, ← toDistr_besselShiftCLM (s - r₂ - (m + (-r₂))) r₁,
    besselShiftCLM_eq_sobolevMap,
    toDistr_sobolevMap_comp_sobolevMap (s - r₂) r₁ (m + (-r₂))
      (Symbol.besselPotential r₁) (Symbol.isUniform_besselPotential r₁)
      (a.comp (Symbol.besselPotential (-r₂)))
      (ha.comp (Symbol.isUniform_besselPotential (-r₂))) u]
  rfl

end BesselConjAction

/-! ### Quantitative general-order `sobolevMap` operator-norm bound and continuity -/

section QuantitativeGeneralBound

private lemma length_le_of_mem_sublists'_revzip {α : Type*} {l : List α} {p : List α × List α}
    (hp : p ∈ l.sublists'.revzip) : p.1.length ≤ l.length ∧ p.2.length ≤ l.length := by
  rw [List.revzip] at hp
  have h := List.of_mem_zip hp
  exact ⟨(List.mem_sublists'.mp h.1).length_le,
    (List.mem_sublists'.mp (List.mem_reverse.mp h.2)).length_le⟩

private lemma list_sum_map_le_const {α : Type*} (l : List α) (f : α → ℝ) {C : ℝ}
    (h : ∀ x ∈ l, f x ≤ C) : (l.map f).sum ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : f a ≤ C := h a (List.mem_cons_self ..)
    have ht : (t.map f).sum ≤ (t.length : ℝ) * C :=
      ih fun x hx ↦ h x (List.mem_cons_of_mem a hx)
    linarith

/-- Uniform right-composition seminorm bound with a fixed uniform symbol `b`. -/
private lemma exists_uniformSeminorm_comp_right_le {n : ℕ} {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    {m₁ m₂ : ℝ} (b : Symbol n V W m₂) (hb : b.IsUniform) (L₁ L₂ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a : Symbol n W U m₁} (_ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ L₁ → δ.length ≤ L₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        ∀ γ δ : List (Fin n), γ.length ≤ L₁ → δ.length ≤ L₂ →
          uniformSeminorm γ δ (a.comp b) ≤ C * Ma := by
  let Mb : ℝ := uniformSeminormSum L₁ L₂ b
  have hMb0 : 0 ≤ Mb := uniformSeminormSum_nonneg L₁ L₂ hb
  let C : ℝ := (2 : ℝ) ^ L₂ * ((2 : ℝ) ^ L₁ * Mb)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {a} ha {Ma} hMa0 hMa γ δ hγ hδ ↦ ?_⟩
  refine (uniformSeminorm_comp_le γ δ ha hb).trans ?_
  have houter :
      (δ.sublists'.revzip.map fun t ↦ (γ.sublists'.revzip.map fun s ↦
        uniformSeminorm s.1 t.1 a * uniformSeminorm s.2 t.2 b).sum).sum ≤
        (δ.sublists'.revzip.length : ℝ) * ((2 : ℝ) ^ L₁ * (Ma * Mb)) := by
    refine list_sum_map_le_const _ _ fun t ht ↦ ?_
    obtain ⟨ht1, ht2⟩ := length_le_of_mem_sublists'_revzip ht
    have hinner :
        (γ.sublists'.revzip.map fun s ↦
          uniformSeminorm s.1 t.1 a * uniformSeminorm s.2 t.2 b).sum ≤
          (γ.sublists'.revzip.length : ℝ) * (Ma * Mb) := by
      refine list_sum_map_le_const _ _ fun s hs ↦ ?_
      obtain ⟨hs1, hs2⟩ := length_le_of_mem_sublists'_revzip hs
      exact mul_le_mul
        (hMa s.1 t.1 (hs1.trans hγ) (ht1.trans hδ))
        (uniformSeminorm_le_uniformSeminormSum L₁ L₂ hb (hs2.trans hγ) (ht2.trans hδ))
        (uniformSeminorm_nonneg s.2 t.2 hb) hMa0
    have hlenγ : (γ.sublists'.revzip.length : ℝ) ≤ (2 : ℝ) ^ L₁ := by
      have h1 : γ.sublists'.revzip.length = 2 ^ γ.length := by
        simp [List.revzip, List.length_sublists']
      rw [h1, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) hγ
    exact hinner.trans (mul_le_mul_of_nonneg_right hlenγ (mul_nonneg hMa0 hMb0))
  have hlenδ : (δ.sublists'.revzip.length : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    have h1 : δ.sublists'.revzip.length = 2 ^ δ.length := by
      simp [List.revzip, List.length_sublists']
    rw [h1, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hδ
  refine houter.trans ?_
  calc (δ.sublists'.revzip.length : ℝ) * ((2 : ℝ) ^ L₁ * (Ma * Mb))
      ≤ (2 : ℝ) ^ L₂ * ((2 : ℝ) ^ L₁ * (Ma * Mb)) :=
        mul_le_mul_of_nonneg_right hlenδ (by positivity)
    _ = C * Ma := by dsimp only [C]; ring

private lemma norm_copy_bessel {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {s₁ s₂ : ℝ} (h : s₁ = s₂) (u : H^{s₁}(E, F)) :
    ‖u.copy s₂ h‖ = ‖u‖ := by
  subst h
  have heq : u.copy s₁ rfl = u :=
    BesselPotentialSpace.ext (BesselPotentialSpace.toDistr_copy u rfl)
  rw [heq]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {l : Filter ℝ}
    {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Quantitative general-order `sobolevMap` operator-norm bound**: for fixed dimension `n`,
finite-dimensional Hilbert space `V`, Sobolev order `s`, and symbol order `m`, there exist
`C ≥ 0` and derivative orders `K₁, K₂` depending only on `(n, V, s, m)` such that every uniform
symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, V))` with uniform seminorms up to `(K₁, K₂)` bounded
by `Ma ≥ 0` satisfies `‖sobolevMap s a ha‖ ≤ C * Ma`. -/
theorem exists_norm_sobolevMap_le (n : ℕ) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (s m : ℝ) :
    ∃ (C : ℝ) (K₁ K₂ : ℕ), 0 ≤ C ∧
      ∀ {a : Symbol n V V m} (ha : a.IsUniform) {Ma : ℝ}, 0 ≤ Ma →
        (∀ γ δ : List (Fin n), γ.length ≤ K₁ → δ.length ≤ K₂ →
          uniformSeminorm γ δ a ≤ Ma) →
        ‖sobolevMap s a ha‖ ≤ C * Ma := by
  obtain ⟨C₀, K, hC₀, hOp⟩ := exists_norm_sobolevMap_zero_le n V
  choose D K₁' K₂' L₁' L₂' hD0 hD using fun (γ δ : List (Fin n)) ↦
    exists_uniformSeminorm_uniformSharp_le (n := n) (V := V) (W := V) (U := V)
      (s - m) (m + (-s)) γ δ
  let M₁ (γ δ : List (Fin n)) : ℝ :=
    uniformSeminormSum (K₁' γ δ) (K₂' γ δ) (Symbol.besselPotential (s - m) : Symbol n V V (s - m))
  have hM₁0 (γ δ : List (Fin n)) : 0 ≤ M₁ γ δ :=
    uniformSeminormSum_nonneg _ _ (Symbol.isUniform_besselPotential (s - m))
  let L₁ : ℕ := Finset.univ.sup fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
    Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
      L₁' (List.ofFn x.2) (List.ofFn y.2)
  let L₂ : ℕ := Finset.univ.sup fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
    Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
      L₂' (List.ofFn x.2) (List.ofFn y.2)
  obtain ⟨Ccomp, hCcomp0, hCcomp⟩ := exists_uniformSeminorm_comp_right_le
    (V := V) (W := V) (U := V) (m₁ := m)
    (Symbol.besselPotential (-s) : Symbol n V V (-s))
    (Symbol.isUniform_besselPotential (-s)) L₁ L₂
  let Dsum : ℝ :=
    ∑ p ∈ Finset.range (K + 1), ∑ q ∈ Finset.range (K + 1),
      ∑ γ : Fin p → Fin n, ∑ δ : Fin q → Fin n,
        D (List.ofFn γ) (List.ofFn δ) * M₁ (List.ofFn γ) (List.ofFn δ)
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hD0 _ _) (hM₁0 _ _)
  let C : ℝ := C₀ * (Dsum * Ccomp)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, L₁, L₂, hC0, fun {a} ha {Ma} hMa0 hMa ↦ ?_⟩
  let c : Symbol n V V 0 :=
    Symbol.inclusion (by ring_nf; exact le_rfl) (besselConjSymbol (s - m) s a ha)
  have hc : c.IsUniform := (isUniform_besselConjSymbol (s - m) s ha).inclusion _
  have hc_bound : ∀ γ δ : List (Fin n), γ.length ≤ K → δ.length ≤ K →
      uniformSeminorm γ δ c ≤ (Dsum * Ccomp) * Ma := by
    intro γ δ hγ hδ
    have hγ_eq : γ = List.ofFn (fun i : Fin γ.length ↦ γ.get i) := (List.ofFn_get γ).symm
    have hδ_eq : δ = List.ofFn (fun i : Fin δ.length ↦ δ.get i) := (List.ofFn_get δ).symm
    let xIdx : Σ p : Fin (K + 1), Fin p.val → Fin n :=
      ⟨⟨γ.length, Nat.lt_succ_of_le hγ⟩, fun i ↦ γ.get i⟩
    let yIdx : Σ q : Fin (K + 1), Fin q.val → Fin n :=
      ⟨⟨δ.length, Nat.lt_succ_of_le hδ⟩, fun i ↦ δ.get i⟩
    have hL1_le : L₁' γ δ ≤ L₁ := by
      rw [hγ_eq, hδ_eq]
      exact (Finset.le_sup (f := fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
          L₁' (List.ofFn xIdx.2) (List.ofFn y.2)) (Finset.mem_univ yIdx)).trans
        (Finset.le_sup (f := fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
          Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
            L₁' (List.ofFn x.2) (List.ofFn y.2)) (Finset.mem_univ xIdx))
    have hL2_le : L₂' γ δ ≤ L₂ := by
      rw [hγ_eq, hδ_eq]
      exact (Finset.le_sup (f := fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
          L₂' (List.ofFn xIdx.2) (List.ofFn y.2)) (Finset.mem_univ yIdx)).trans
        (Finset.le_sup (f := fun x : Σ p : Fin (K + 1), Fin p.val → Fin n ↦
          Finset.univ.sup fun y : Σ q : Fin (K + 1), Fin q.val → Fin n ↦
            L₂' (List.ofFn x.2) (List.ofFn y.2)) (Finset.mem_univ xIdx))
    have hDM_le : D γ δ * M₁ γ δ ≤ Dsum := by
      rw [hγ_eq, hδ_eq]
      have h1 : D (List.ofFn (fun i : Fin γ.length ↦ γ.get i))
            (List.ofFn (fun i : Fin δ.length ↦ δ.get i)) *
          M₁ (List.ofFn (fun i : Fin γ.length ↦ γ.get i))
            (List.ofFn (fun i : Fin δ.length ↦ δ.get i)) ≤
          ∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') *
              M₁ (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') :=
        Finset.single_le_sum
          (f := fun δ' : Fin δ.length → Fin n ↦
            D (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') *
              M₁ (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ'))
          (fun _ _ ↦ mul_nonneg (hD0 _ _) (hM₁0 _ _)) (Finset.mem_univ _)
      have h2 : (∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ') *
              M₁ (List.ofFn (fun i : Fin γ.length ↦ γ.get i)) (List.ofFn δ')) ≤
          ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ') :=
        Finset.single_le_sum
          (f := fun γ' : Fin γ.length → Fin n ↦ ∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hD0 _ _) (hM₁0 _ _))
          (Finset.mem_univ _)
      have h3 : (∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin δ.length → Fin n,
            D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ')) ≤
          ∑ q ∈ Finset.range (K + 1),
            ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
              D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ') :=
        Finset.single_le_sum
          (f := fun q ↦ ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
            D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (hD0 _ _) (hM₁0 _ _))
          (Finset.mem_range_succ_iff.2 hδ)
      have h4 : (∑ q ∈ Finset.range (K + 1),
            ∑ γ' : Fin γ.length → Fin n, ∑ δ' : Fin q → Fin n,
              D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ')) ≤ Dsum :=
        Finset.single_le_sum
          (f := fun p ↦ ∑ q ∈ Finset.range (K + 1),
            ∑ γ' : Fin p → Fin n, ∑ δ' : Fin q → Fin n,
              D (List.ofFn γ') (List.ofFn δ') * M₁ (List.ofFn γ') (List.ofFn δ'))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hD0 _ _) (hM₁0 _ _))
          (Finset.mem_range_succ_iff.2 hγ)
      exact ((h1.trans h2).trans h3).trans h4
    refine (uniformSeminorm_inclusion_le _ γ δ
      (isUniform_besselConjSymbol (s - m) s ha)).trans ?_
    rw [besselConjSymbol_def]
    have hsharp := hD γ δ (Symbol.isUniform_besselPotential (s - m))
      (ha.comp (Symbol.isUniform_besselPotential (-s))) (hM₁0 γ δ) (mul_nonneg hCcomp0 hMa0)
      (fun γ' δ' hγ' hδ' ↦
        uniformSeminorm_le_uniformSeminormSum _ _ (Symbol.isUniform_besselPotential (s -
          m)) hγ' hδ')
      (fun γ' δ' hγ' hδ' ↦
        hCcomp ha hMa0 hMa γ' δ' (hγ'.trans hL1_le) (hδ'.trans hL2_le))
    calc uniformSeminorm γ δ (Symbol.uniformSharp (Symbol.besselPotential (s - m))
            (a.comp (Symbol.besselPotential (-s)))
            (ha.comp (Symbol.isUniform_besselPotential (-s))))
        ≤ D γ δ * M₁ γ δ * (Ccomp * Ma) := hsharp
      _ ≤ Dsum * (Ccomp * Ma) := mul_le_mul_of_nonneg_right hDM_le (mul_nonneg hCcomp0 hMa0)
      _ = Dsum * Ccomp * Ma := by ring
  have hOp_c : ‖sobolevMap 0 c hc‖ ≤ C * Ma := by
    calc ‖sobolevMap 0 c hc‖
        ≤ C₀ * ((Dsum * Ccomp) * Ma) := hOp hc (by positivity) hc_bound
      _ = C * Ma := by dsimp only [C]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC0 hMa0) fun v ↦ ?_
  let u₀ : H^{s - s}(CoordinateSpace n, V) := besselShiftCLM s s v
  let u : H^{0}(CoordinateSpace n, V) := u₀.copy 0 (sub_self s)
  have hconj := toDistr_besselShiftCLM_sobolevMap s (s - m) s a ha u₀
  rw [besselShiftCLM_neg_cancel s s v] at hconj
  have hcopy_eq :
      (besselShiftCLM (s - m) (s - m) (sobolevMap s a ha v)).copy ((0 : ℝ) - 0) (by ring) =
        sobolevMap 0 c hc u := by
    apply BesselPotentialSpace.ext
    rw [BesselPotentialSpace.toDistr_copy _ (by ring), hconj,
      ← toDistr_sobolevMap_inclusion (s - s) (by ring_nf; exact le_rfl)
        (besselConjSymbol (s - m) s a ha) (isUniform_besselConjSymbol (s - m) s ha) u₀,
      ← toDistr_sobolevMap_copy (sub_self s) c hc u₀]
  calc ‖sobolevMap s a ha v‖
      = ‖besselShiftCLM (s - m) (s - m) (sobolevMap s a ha v)‖ :=
        (norm_besselShiftCLM_apply (s - m) (s - m) _).symm
    _ = ‖(besselShiftCLM (s - m) (s - m) (sobolevMap s a ha v)).copy ((0 : ℝ) - 0) (by ring)‖ :=
        (norm_copy_bessel (by ring) _).symm
    _ = ‖sobolevMap 0 c hc u‖ := by rw [hcopy_eq]
    _ ≤ ‖sobolevMap 0 c hc‖ * ‖u‖ := (sobolevMap 0 c hc).le_opNorm u
    _ = ‖sobolevMap 0 c hc‖ * ‖v‖ := by
        rw [norm_copy_bessel (sub_self s) u₀, norm_besselShiftCLM_apply]
    _ ≤ C * Ma * ‖v‖ := mul_le_mul_of_nonneg_right hOp_c (norm_nonneg v)

/-- **Operator-norm continuity of `t ↦ sobolevMap s (a t)`** for arbitrary uniform continuous
families `a ∈ C(S, S^m_{\mathrm{unif}})` without spatial-constancy assumptions. -/
theorem ContinuousOnUniform.continuousOn_sobolevMap_general {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (s : ℝ) {m : ℝ} {S : Set ℝ} {a : ℝ → Symbol n V V m}
    (ha : ContinuousOnUniform S a) (haU : ∀ t, (a t).IsUniform) :
    ContinuousOn (fun t ↦ sobolevMap s (a t) (haU t)) S := by
  obtain ⟨C, K₁, K₂, hC0, hC⟩ := exists_norm_sobolevMap_le n V s m
  intro t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  let M_diff : ℝ → ℝ := fun t ↦ uniformSeminormSum K₁ K₂ (a t - a t₀)
  have hM_diff : Tendsto M_diff (𝓝[S] t₀) (𝓝 0) := by
    have h := tendsto_finset_sum_nhds (Finset.univ : Finset (Fin (K₁ + 1))) fun p _ ↦
      tendsto_finset_sum_nhds (Finset.univ : Finset (Fin p → Fin n)) fun u _ ↦
        tendsto_finset_sum_nhds (Finset.univ : Finset (Fin (K₂ + 1))) fun q _ ↦
          tendsto_finset_sum_nhds (Finset.univ : Finset (Fin q → Fin n)) fun v _ ↦
            ((continuousOnUniform_iff S a).mp ha).2 (List.ofFn u) (List.ofFn v) t₀ ht₀
    simpa only [M_diff, uniformSeminormSum_def, Finset.sum_const_zero] using h
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun t _ ↦ ?_)
    (by simpa only [mul_zero] using hM_diff.const_mul C)
  have hsubU : (a t - a t₀).IsUniform := isUniform_sub (haU t) (haU t₀)
  rw [← sobolevMap_sub s (haU t) (haU t₀) hsubU]
  exact hC hsubU (uniformSeminormSum_nonneg K₁ K₂ hsubU)
    (fun γ δ hγ hδ ↦ uniformSeminorm_le_uniformSeminormSum K₁ K₂ hsubU hγ hδ)

/-- Uniform operator-norm bound for `t ↦ sobolevMap s (a t)` on `[0, T]` whenever
`a ∈ C([0, T], S^m_{\mathrm{unif}})`. -/
theorem ContinuousOnUniform.exists_norm_sobolevMap_bound_on_Icc {n : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
    (s : ℝ) {m T : ℝ} {a : ℝ → Symbol n V V m}
    (ha : ContinuousOnUniform (Set.Icc 0 T) a) (haU : ∀ t, (a t).IsUniform) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc 0 T, ‖sobolevMap s (a t) (haU t)‖ ≤ M := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn
      (ContinuousOnUniform.continuousOn_sobolevMap_general s ha haU)
  exact ⟨max M₀ 0, le_max_right _ _, fun t ht ↦ (hM₀ t ht).trans (le_max_left _ _)⟩

end QuantitativeGeneralBound

/-! ### Scalar Bessel conjugation decomposition (`Λ^r Op(a) Λ^{-r} = Op(a) + Op(R)`) -/

section ScalarBesselConj

variable {n : ℕ}

/-- The order-`(m - 1)` remainder symbol `besselConjSymbol r r a ha - a` for a uniform scalar
symbol `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(ℂ, ℂ))`. -/
def besselConjRemainder (r : ℝ) {m : ℝ} (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) :
    Symbol n ℂ ℂ (m - 1) :=
  Symbol.inclusion (by push_cast; linarith)
    (Symbol.uniformSharpRemainder (Symbol.besselPotential r)
      (Symbol.isUniform_besselPotential r)
      (a.comp (Symbol.besselPotential (-r)))
      (ha.comp (Symbol.isUniform_besselPotential (-r))) 1)

/-- Definitional unfolding of `PaperLib.PseudodifferentialHyperbolic.besselConjRemainder`. -/
theorem besselConjRemainder_def (r : ℝ) {m : ℝ} (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) :
    besselConjRemainder r a ha =
      Symbol.inclusion (by push_cast; linarith)
        (Symbol.uniformSharpRemainder (Symbol.besselPotential r)
          (Symbol.isUniform_besselPotential r)
          (a.comp (Symbol.besselPotential (-r)))
          (ha.comp (Symbol.isUniform_besselPotential (-r))) 1) := by
  rw [besselConjRemainder]

/-- `besselConjRemainder r a ha` satisfies global uniform symbol estimates. -/
theorem isUniform_besselConjRemainder (r : ℝ) {m : ℝ} {a : Symbol n ℂ ℂ m} (ha : a.IsUniform) :
    (besselConjRemainder r a ha).IsUniform :=
  (Symbol.isUniform_uniformSharpRemainder _ _ _ _ 1).inclusion _

/-- `ContinuousOnUniform` is preserved by `besselConjRemainder`. -/
theorem ContinuousOnUniform.besselConjRemainder (r : ℝ) {m : ℝ} {S : Set ℝ}
    {a : ℝ → Symbol n ℂ ℂ m} (ha : ContinuousOnUniform S a) (haU : ∀ t, (a t).IsUniform) :
    ContinuousOnUniform S (fun t ↦
      PaperLib.PseudodifferentialHyperbolic.besselConjRemainder r (a t) (haU t)) := by
  have heq :
      (fun t ↦ PaperLib.PseudodifferentialHyperbolic.besselConjRemainder r (a t) (haU t)) =
      fun t ↦ Symbol.inclusion (by push_cast; linarith)
        (Symbol.uniformSharpRemainder (Symbol.besselPotential r)
          (Symbol.isUniform_besselPotential r)
          ((a t).comp (Symbol.besselPotential (-r)))
          ((haU t).comp (Symbol.isUniform_besselPotential (-r))) 1) :=
    funext fun t ↦ besselConjRemainder_def r (a t) (haU t)
  rw [heq]
  exact (ContinuousOnUniform.uniformSharpRemainder
    (continuousOnUniform_const S (Symbol.isUniform_besselPotential r))
    (ha.comp (continuousOnUniform_const S (Symbol.isUniform_besselPotential (-r))))
    (fun _ ↦ Symbol.isUniform_besselPotential r)
    (fun t ↦ (haU t).comp (Symbol.isUniform_besselPotential (-r))) 1).inclusion _

/-- Pointwise symbol decomposition for same-order Bessel conjugation of a scalar uniform symbol:
`besselConjSymbol r r a ha = a + besselConjRemainder r a ha`. -/
theorem coefficient_besselConjSymbol_eq_add_remainder (r : ℝ) {m : ℝ}
    (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) (p : CoordinateSpace n × CoordinateSpace n) :
    (besselConjSymbol r r a ha).coefficient p =
      a.coefficient p + (besselConjRemainder r a ha).coefficient p := by
  have hsub := Symbol.coefficient_uniformSharp_sub_comp
    (Symbol.besselPotential r : Symbol n ℂ ℂ r) (Symbol.isUniform_besselPotential r)
    (a.comp (Symbol.besselPotential (-r))) (ha.comp (Symbol.isUniform_besselPotential (-r))) p
  have hcomp :
      ((Symbol.besselPotential r : Symbol n ℂ ℂ r).comp
        (a.comp (Symbol.besselPotential (-r)))).coefficient p = a.coefficient p := by
    rw [Symbol.coefficient_comp, Symbol.coefficient_comp,
      Symbol.coefficient_besselPotential, Symbol.coefficient_besselPotential]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id, smul_smul]
    have hmul :
        (((1 + ‖(2 * π)⁻¹ • p.2‖ ^ 2) ^ ((-r) / 2) : ℝ) : ℂ) *
          (((1 + ‖(2 * π)⁻¹ • p.2‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity : (0 : ℝ) < 1 +
        ‖(2 * π)⁻¹ • p.2‖ ^ 2)]
      have hzero : -r / 2 + r / 2 = 0 := by ring
      rw [hzero, Real.rpow_zero, Complex.ofReal_one]
    rw [hmul, one_smul]
  rw [besselConjSymbol_def, besselConjRemainder_def, Symbol.coefficient_inclusion, ← hsub, hcomp]
  abel

/-- **Distributional decomposition of same-order Bessel conjugation for scalar symbols**:
`Λ^r Op(a) Λ^{-r} u = Op(a) u + Op(besselConjRemainder r a ha) u` in `𝓢'(ℝⁿ, ℂ)`. -/
theorem toDistr_besselShiftCLM_sobolevMap_same_order (s r : ℝ) {m : ℝ}
    (a : Symbol n ℂ ℂ m) (ha : a.IsUniform) (u : H^{s - r}(CoordinateSpace n, ℂ)) :
    (besselShiftCLM (s - m) r
        (sobolevMap s a ha ((besselShiftCLM (s - r) (-r) u).copy s (by ring)))).toDistr =
      (sobolevMap (s - r) a ha u).toDistr +
        (sobolevMap (s - r) (besselConjRemainder r a ha)
          (isUniform_besselConjRemainder r ha) u).toDistr := by
  rw [toDistr_besselShiftCLM_sobolevMap s r r a ha u]
  let lhsSym : Symbol n ℂ ℂ m :=
    Symbol.inclusion (by linarith : r + (m + (-r)) ≤ m) (besselConjSymbol r r a ha)
  let remSym : Symbol n ℂ ℂ m :=
    Symbol.inclusion (by linarith : m - 1 ≤ m) (besselConjRemainder r a ha)
  have hlhsU : lhsSym.IsUniform := (isUniform_besselConjSymbol r r ha).inclusion _
  have hremU : remSym.IsUniform := (isUniform_besselConjRemainder r ha).inclusion _
  have hsym_eq : lhsSym = a + remSym := by
    ext1
    funext p
    simp only [lhsSym, remSym, Symbol.coefficient_inclusion, Symbol.coefficient_add, Pi.add_apply]
    exact coefficient_besselConjSymbol_eq_add_remainder r a ha p
  have hcongr : ∀ {s₁ s₂ : Symbol n ℂ ℂ m} (h₁ : s₁.IsUniform) (h₂ : s₂.IsUniform),
      s₁ = s₂ → sobolevMap (s - r) s₁ h₁ u = sobolevMap (s - r) s₂ h₂ u := by
    rintro _ _ h₁ h₂ rfl
    rw [sobolevMap_congr_proof (s - r) _ h₁ h₂]
  rw [← toDistr_sobolevMap_inclusion (s - r) (by linarith : r + (m + (-r)) ≤ m)
      (besselConjSymbol r r a ha) (isUniform_besselConjSymbol r r ha) u,
    hcongr hlhsU (ha.add hremU) hsym_eq, sobolevMap_add (s - r) ha hremU, add_apply,
    BesselPotentialSpace.toDistr_add,
    toDistr_sobolevMap_inclusion (s - r) (by linarith : m - 1 ≤ m)
      (besselConjRemainder r a ha) (isUniform_besselConjRemainder r ha) u]

end ScalarBesselConj

end PaperLib.PseudodifferentialHyperbolic
