module

public import Mathlib.Algebra.Module.Submodule.Order
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory

/-!
# Vector Lattices, Daniell Integrals, and the Unital Daniell–Stone Representation Theorem

This module formalizes vector sublattices $H \subseteq (\Omega \to \mathbb{R})$, the generated
$\sigma$-algebra $\sigma(H)$, Daniell order-continuous positive linear functionals, and the unital
Daniell–Stone representation theorem on an arbitrary type $\Omega$:

1. `PaperLib.MeasureTheory.IsVectorSublattice` provides closure under positive/negative parts,
   `max`/`min` (`\sqcup`/`\sqcap`), and constant truncations when
   $(1 : \Omega \to \mathbb{R}) \in H$; `PaperLib.MeasureTheory.latticeGeneratedMeasurableSpace`
   defines $\sigma(H) = \bigsqcup_{f \in H} f^*\mathcal{B}(\mathbb{R})$.
2. `PaperLib.MeasureTheory.IsDaniellIntegral` expresses order-continuity along antitone sequences
   converging pointwise to $0$, yielding
   `PaperLib.MeasureTheory.IsDaniellIntegral.ofReal_apply_le_iSup`.
3. When $(1 : \Omega \to \mathbb{R}) \in H$,
   `PaperLib.MeasureTheory.existsUnique_measure_of_isDaniellIntegral` constructs the unique finite
   representing measure on $(\Omega, \sigma(H))$ (with total mass
   `PaperLib.MeasureTheory.measure_univ_of_integral_eq`), specializing when $I(1) = 1$ to
   `PaperLib.MeasureTheory.existsUnique_probabilityMeasure_of_isDaniellIntegral`.
4. `PaperLib.MeasureTheory.boundedMeasurableSubmodule` and
   `PaperLib.MeasureTheory.boundedMeasurableIntegral` realize finite/probability measures via
   `Measure.trim`, while `PaperLib.MeasureTheory.seqLimitFunctional` on
   `PaperLib.MeasureTheory.convergentSeqSubmodule` over $\mathbb{N}$ witnesses failure of
   `IsDaniellIntegral` and non-existence of countably additive representing measures.

## Main definitions

- `PaperLib.MeasureTheory.IsVectorSublattice`,
  `PaperLib.MeasureTheory.latticeGeneratedMeasurableSpace`
- `PaperLib.MeasureTheory.IsDaniellIntegral`
- `PaperLib.MeasureTheory.boundedMeasurableSubmodule`,
  `PaperLib.MeasureTheory.boundedMeasurableIntegral`
- `PaperLib.MeasureTheory.convergentSeqSubmodule`,
  `PaperLib.MeasureTheory.seqLimitFunctional`

## Main results

- `PaperLib.MeasureTheory.IsDaniellIntegral.ofReal_apply_le_iSup`
- `PaperLib.MeasureTheory.existsUnique_measure_of_isDaniellIntegral`,
  `PaperLib.MeasureTheory.measure_univ_of_integral_eq`,
  `PaperLib.MeasureTheory.nonempty_of_apply_ne_zero`,
  `PaperLib.MeasureTheory.existsUnique_probabilityMeasure_of_isDaniellIntegral`
- `PaperLib.MeasureTheory.isDaniellIntegral_boundedMeasurableIntegral`,
  `PaperLib.MeasureTheory.integral_trim_boundedMeasurableSubmodule`
- `PaperLib.MeasureTheory.not_isDaniellIntegral_seqLimitFunctional`,
  `PaperLib.MeasureTheory.not_exists_measure_integral_eq_seqLimitFunctional`

## References

- P. J. Daniell, *A General Form of Integral*, Annals of Mathematics **19** (1918), 279–294,
  DOI: `10.2307/1967495`.
- M. H. Stone, *Notes on Integration*, Proc. Natl. Acad. Sci. **34** (1948), 336–342,
  DOI: `10.1073/pnas.34.7.336`.
- R. M. Dudley, *Real Analysis and Probability*, Cambridge University Press (2002),
  DOI: `10.1017/cbo9780511755347`.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag (2007),
  DOI: `10.1007/978-3-540-34514-5`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis*, Springer-Verlag (2006),
  DOI: `10.1007/3-540-29587-9`.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

section VectorSublattice

variable {Ω : Type*}

/-- An $\mathbb{R}$-submodule $H \subseteq (\Omega \to \mathbb{R})$ is a vector sublattice (Riesz
subspace) if it is closed under pointwise absolute value $|f|(\omega) = |f(\omega)|$. -/
def IsVectorSublattice (H : Submodule ℝ (Ω → ℝ)) : Prop := ∀ ⦃f : Ω → ℝ⦄, f ∈ H → |f| ∈ H

theorem isVectorSublattice_def (H : Submodule ℝ (Ω → ℝ)) :
    IsVectorSublattice H = ∀ ⦃f : Ω → ℝ⦄, f ∈ H → |f| ∈ H := by rfl

@[grind =]
theorem isVectorSublattice_iff {H : Submodule ℝ (Ω → ℝ)} :
    IsVectorSublattice H ↔ ∀ ⦃f : Ω → ℝ⦄, f ∈ H → |f| ∈ H := by rfl

section Closure

variable {H : Submodule ℝ (Ω → ℝ)}

/-- Pointwise absolute value closure for `PaperLib.MeasureTheory.IsVectorSublattice`. -/
theorem IsVectorSublattice.abs_mem (hlat : IsVectorSublattice H) {f : Ω → ℝ} (hf : f ∈ H) :
    |f| ∈ H := by exact hlat hf

/-- Positive-part closure $\omega \mapsto \max(f(\omega), 0)$ for `IsVectorSublattice`. -/
theorem IsVectorSublattice.posPart_mem (hlat : IsVectorSublattice H) {f : Ω → ℝ} (hf : f ∈ H) :
    (fun ω ↦ max (f ω) 0) ∈ H := by
  have heq : (fun ω ↦ max (f ω) 0) = (2 : ℝ)⁻¹ • (f + |f|) := by
    ext ω; simp only [Pi.smul_apply, Pi.add_apply, Pi.abs_apply, smul_eq_mul]
    rcases le_total 0 (f ω) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  exact heq ▸ H.smul_mem (2 : ℝ)⁻¹ (H.add_mem hf (hlat hf))

/-- Negative-part closure $\omega \mapsto \max(-f(\omega), 0)$ for `IsVectorSublattice`. -/
theorem IsVectorSublattice.negPart_mem (hlat : IsVectorSublattice H) {f : Ω → ℝ} (hf : f ∈ H) :
    (fun ω ↦ max (-f ω) 0) ∈ H := hlat.posPart_mem (H.neg_mem hf)

/-- Pointwise binary `max` closure for `PaperLib.MeasureTheory.IsVectorSublattice`. -/
theorem IsVectorSublattice.max_mem (hlat : IsVectorSublattice H) {f g : Ω → ℝ} (hf : f ∈ H)
    (hg : g ∈ H) : (fun ω ↦ max (f ω) (g ω)) ∈ H := by
  have heq : (fun ω ↦ max (f ω) (g ω)) = g + fun ω ↦ max ((f - g) ω) 0 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply]
    rcases le_total (g ω) (f ω) with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right h, max_eq_right (sub_nonpos.mpr h), add_zero]
  exact heq ▸ H.add_mem hg (hlat.posPart_mem (H.sub_mem hf hg))

/-- Lattice `⊔` closure for `PaperLib.MeasureTheory.IsVectorSublattice`. -/
theorem IsVectorSublattice.sup_mem (hlat : IsVectorSublattice H) {f g : Ω → ℝ} (hf : f ∈ H)
    (hg : g ∈ H) : f ⊔ g ∈ H := hlat.max_mem hf hg

/-- Pointwise binary `min` closure for `PaperLib.MeasureTheory.IsVectorSublattice`. -/
theorem IsVectorSublattice.min_mem (hlat : IsVectorSublattice H) {f g : Ω → ℝ} (hf : f ∈ H)
    (hg : g ∈ H) : (fun ω ↦ min (f ω) (g ω)) ∈ H := by
  have heq : (fun ω ↦ min (f ω) (g ω)) = -fun ω ↦ max ((-f) ω) ((-g) ω) := by
    ext ω; simp only [Pi.neg_apply]
    rcases le_total (f ω) (g ω) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  exact heq ▸ H.neg_mem (hlat.max_mem (H.neg_mem hf) (H.neg_mem hg))

/-- Lattice `⊓` closure for `PaperLib.MeasureTheory.IsVectorSublattice`. -/
theorem IsVectorSublattice.inf_mem (hlat : IsVectorSublattice H) {f g : Ω → ℝ} (hf : f ∈ H)
    (hg : g ∈ H) : f ⊓ g ∈ H := hlat.min_mem hf hg

/-- Upper constant truncation $\omega \mapsto \min(f(\omega), c)$ in a unital vector sublattice. -/
theorem IsVectorSublattice.min_const_mem (hlat : IsVectorSublattice H) (h1 : (1 : Ω → ℝ) ∈ H)
    {f : Ω → ℝ} (hf : f ∈ H) (c : ℝ) : (fun ω ↦ min (f ω) c) ∈ H :=
  hlat.min_mem hf (by simpa [Pi.smul_def] using H.smul_mem c h1)

/-- Lower constant truncation $\omega \mapsto \max(f(\omega), c)$ in a unital vector sublattice. -/
theorem IsVectorSublattice.max_const_mem (hlat : IsVectorSublattice H) (h1 : (1 : Ω → ℝ) ∈ H)
    {f : Ω → ℝ} (hf : f ∈ H) (c : ℝ) : (fun ω ↦ max (f ω) c) ∈ H :=
  hlat.max_mem hf (by simpa [Pi.smul_def] using H.smul_mem c h1)

end Closure

/-- The $\sigma$-algebra $\sigma(H) = \bigsqcup_{f \in H} f^*\mathcal{B}(\mathbb{R})$ on $\Omega$
generated by the Borel pullbacks of all functions in $H$. -/
@[instance_reducible]
def latticeGeneratedMeasurableSpace (H : Submodule ℝ (Ω → ℝ)) : MeasurableSpace Ω :=
  ⨆ f : H, MeasurableSpace.comap f.val inferInstance

theorem latticeGeneratedMeasurableSpace_def (H : Submodule ℝ (Ω → ℝ)) :
    latticeGeneratedMeasurableSpace H = ⨆ f : H, MeasurableSpace.comap f.val inferInstance := by rfl

/-- Every function $f \in H$ is measurable with respect to `latticeGeneratedMeasurableSpace H`. -/
theorem measurable_of_mem_latticeGeneratedMeasurableSpace {H : Submodule ℝ (Ω → ℝ)} {f : Ω → ℝ}
    (hf : f ∈ H) : @Measurable Ω ℝ (latticeGeneratedMeasurableSpace H) _ f := by
  exact measurable_iff_comap_le.mpr
    (le_iSup (fun g : H ↦ MeasurableSpace.comap g.val inferInstance) ⟨f, hf⟩)

/-- Every bundled element $f : H$ is measurable for `latticeGeneratedMeasurableSpace H`. -/
theorem measurable_coe_latticeGeneratedMeasurableSpace (H : Submodule ℝ (Ω → ℝ)) (f : H) :
    @Measurable Ω ℝ (latticeGeneratedMeasurableSpace H) _ f.val :=
  measurable_of_mem_latticeGeneratedMeasurableSpace f.property

@[grind =]
theorem latticeGeneratedMeasurableSpace_le_iff {H : Submodule ℝ (Ω → ℝ)} {m : MeasurableSpace Ω} :
    latticeGeneratedMeasurableSpace H ≤ m ↔ ∀ f : H, @Measurable Ω ℝ m _ f.val := by
  rw [latticeGeneratedMeasurableSpace_def, iSup_le_iff]
  exact forall_congr' fun f ↦ measurable_iff_comap_le.symm

end VectorSublattice

section DaniellIntegral

variable {Ω : Type*}

/-- A positive linear functional $I : H \to_p[\mathbb{R}] \mathbb{R}$ is a Daniell integral if for
every antitone sequence $u : \mathbb{N} \to H$ converging pointwise to $0$ on $\Omega$, the values
$I(u_n)$ converge to $0$. -/
def IsDaniellIntegral (H : Submodule ℝ (Ω → ℝ)) (I : H →ₚ[ℝ] ℝ) : Prop :=
  ∀ ⦃u : ℕ → H⦄, Antitone u → (∀ ω : Ω, Tendsto (fun n ↦ (u n).val ω) atTop (𝓝 0)) →
    Tendsto (fun n ↦ I (u n)) atTop (𝓝 0)

theorem isDaniellIntegral_def (H : Submodule ℝ (Ω → ℝ)) (I : H →ₚ[ℝ] ℝ) :
    IsDaniellIntegral H I = ∀ ⦃u : ℕ → H⦄, Antitone u →
      (∀ ω : Ω, Tendsto (fun n ↦ (u n).val ω) atTop (𝓝 0)) →
      Tendsto (fun n ↦ I (u n)) atTop (𝓝 0) := by rfl

@[grind =]
theorem isDaniellIntegral_iff {H : Submodule ℝ (Ω → ℝ)} {I : H →ₚ[ℝ] ℝ} :
    IsDaniellIntegral H I ↔ ∀ ⦃u : ℕ → H⦄, Antitone u →
      (∀ ω : Ω, Tendsto (fun n ↦ (u n).val ω) atTop (𝓝 0)) →
      Tendsto (fun n ↦ I (u n)) atTop (𝓝 0) := by rfl

/-- **Monotone Dini Domination**: if $H$ is a vector sublattice, $I$ is a Daniell integral on $H$,
$u : \mathbb{N} \to H$ is monotone nondecreasing with $0 \le u_n$, and $g \in H$ has positive-part
defects $\max(g(\omega) - u_n(\omega), 0) \to 0$ pointwise on $\Omega$, then
$\mathrm{ofReal}(I(g)) \le \bigsqcup_n \mathrm{ofReal}(I(u_n))$. -/
theorem IsDaniellIntegral.ofReal_apply_le_iSup {H : Submodule ℝ (Ω → ℝ)} {I : H →ₚ[ℝ] ℝ}
    (hlat : IsVectorSublattice H) (hdaniell : IsDaniellIntegral H I) {u : ℕ → H}
    (hu_mono : Monotone u) (hu_nonneg : ∀ n, 0 ≤ u n) {g : H}
    (hg : ∀ ω : Ω, Tendsto (fun n ↦ max (g.val ω - (u n).val ω) 0) atTop (𝓝 0)) :
    ENNReal.ofReal (I g) ≤ ⨆ n : ℕ, ENNReal.ofReal (I (u n)) := by
  set S : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (I (u n))
  by_cases hS : S = ⊤
  · exact hS ▸ le_top
  let d : ℕ → H := fun n ↦
    ⟨fun ω ↦ max (g.val ω - (u n).val ω) 0, hlat.posPart_mem (H.sub_mem g.property (u n).property)⟩
  have hd_nonneg : ∀ n, 0 ≤ d n := fun _ _ ↦ le_max_right _ 0
  have hd_tendsto : Tendsto (fun n ↦ I (d n)) atTop (𝓝 0) :=
    hdaniell (fun _ _ hmn ω ↦ max_le_max_right 0 (sub_le_sub_left (hu_mono hmn ω) (g.val ω))) hg
  have hIg_each : ∀ n : ℕ, I g ≤ I (d n) + S.toReal := fun n ↦ by
    have hg_le : g ≤ d n + u n := fun ω ↦ by
      change g.val ω ≤ max (g.val ω - (u n).val ω) 0 + (u n).val ω
      linarith [le_max_left (g.val ω - (u n).val ω) 0]
    have hof : ENNReal.ofReal (I g) ≤ ENNReal.ofReal (I (d n)) + S :=
      (ENNReal.ofReal_le_ofReal (by simpa only [map_add] using OrderHomClass.mono I hg_le)).trans
        ((ENNReal.ofReal_add (I.map_nonneg (hd_nonneg n)) (I.map_nonneg (hu_nonneg n))).trans_le
          (add_le_add_right (le_iSup (fun k ↦ ENNReal.ofReal (I (u k))) n) _))
    simpa only [ENNReal.toReal_add ENNReal.ofReal_ne_top hS,
      ENNReal.toReal_ofReal (I.map_nonneg (hd_nonneg n))] using
      (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hS⟩)).mp hof
  exact (ENNReal.ofReal_le_iff_le_toReal hS).mpr (ge_of_tendsto
    (by simpa only [zero_add] using hd_tendsto.add_const S.toReal) (Eventually.of_forall hIg_each))

end DaniellIntegral

section UnitalDaniellStone

variable {Ω : Type*}

private abbrev UpSeq (H : Submodule ℝ (Ω → ℝ)) : Type _ :=
  {u : ℕ → H // Monotone u ∧ ∀ n : ℕ, 0 ≤ u n}

private noncomputable def upLimFun {H : Submodule ℝ (Ω → ℝ)} (u : UpSeq H) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((u.val n).val ω)

private noncomputable def upLimInt {H : Submodule ℝ (Ω → ℝ)} (I : H →ₚ[ℝ] ℝ) (u : UpSeq H) :
    ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal (I (u.val n))

private lemma coe_finset_sum_apply {ι : Type*} {H : Submodule ℝ (Ω → ℝ)} (s : Finset ι)
    (F : ι → H) (ω : Ω) : (∑ i ∈ s, F i).val ω = ∑ i ∈ s, (F i).val ω := by
  classical induction s using Finset.induction with
  | empty => rfl
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma iSup_add_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n : ℕ, (a n + b n)) = (⨆ n : ℕ, a n) + ⨆ n : ℕ, b n := by
  refine le_antisymm (iSup_le fun n ↦ add_le_add (le_iSup a n) (le_iSup b n)) ?_
  rw [ENNReal.add_iSup]; refine iSup_le fun j ↦ ?_; rw [ENNReal.iSup_add]
  exact iSup_le fun i ↦ (add_le_add (ha (le_max_left i j)) (hb (le_max_right i j))).trans
    (le_iSup (fun n ↦ a n + b n) (max i j))

private lemma iSup_inf_of_monotone {a b : ℕ → ℝ≥0∞} (ha : Monotone a) (hb : Monotone b) :
    (⨆ n : ℕ, (a n ⊓ b n)) = (⨆ n : ℕ, a n) ⊓ ⨆ n : ℕ, b n := by
  refine le_antisymm (le_inf (iSup_mono fun _ ↦ inf_le_left) (iSup_mono fun _ ↦ inf_le_right)) ?_
  rw [iSup_inf_eq]; refine iSup_le fun i ↦ ?_; rw [inf_iSup_eq]
  exact iSup_le fun j ↦ (inf_le_inf (ha (le_max_left i j)) (hb (le_max_right i j))).trans
    (le_iSup (fun n ↦ a n ⊓ b n) (max i j))

private lemma finset_sum_iSup_of_monotone {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ≥0∞}
    (hF : ∀ i ∈ s, Monotone (F i)) : (∑ i ∈ s, ⨆ m : ℕ, F i m) = ⨆ m : ℕ, ∑ i ∈ s, F i m := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hFs : ∀ i ∈ s, Monotone (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha, ih hFs]
    exact (iSup_add_of_monotone (hF a (Finset.mem_insert_self a s))
      (fun _ _ hm ↦ Finset.sum_le_sum fun i hi ↦ hFs i hi hm)).symm

private lemma inv_two_pow_pos (n : ℕ) : 0 < ((2 : ℝ)⁻¹) ^ n := pow_pos (by norm_num) n

private lemma mul_two_pow_inv (x : ℝ) (n : ℕ) : x * (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n = x := by
  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]

private lemma mul_inv_two_pow (x : ℝ) (n : ℕ) : x * ((2 : ℝ)⁻¹) ^ n * (2 : ℝ) ^ n = x := by
  rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]

private noncomputable def dyadicStep (n k : ℕ) : ℝ := ((k : ℝ) + 1) * ((2 : ℝ)⁻¹) ^ n

private noncomputable def dyadicSimple (f : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (4 ^ n),
    ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) * {ω' : Ω | dyadicStep n k < f ω'}.indicator 1 ω

private lemma sum_range_two_mul (M : ℕ) (term : ℕ → ℝ) :
    ∑ j ∈ Finset.range (2 * M), term j =
      ∑ k ∈ Finset.range M, (term (2 * k) + term (2 * k + 1)) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
      add_assoc]

section PrivateHelpers

variable {H : Submodule ℝ (Ω → ℝ)}

private lemma upLimInt_le_of_upLimFun_le (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    {I : H →ₚ[ℝ] ℝ} (hdaniell : IsDaniellIntegral H I) {u v : UpSeq H}
    (huv : ∀ ω : Ω, upLimFun u ω ≤ upLimFun v ω) : upLimInt I u ≤ upLimInt I v := by
  by_cases hv_top : upLimInt I v = ⊤
  · exact hv_top ▸ le_top
  refine iSup_le fun k ↦ (ENNReal.ofReal_le_iff_le_toReal hv_top).mpr ?_
  let oneH : H := ⟨1, h1⟩
  have hbound : ∀ m : ℕ, I (u.val k) ≤ (upLimInt I v).toReal + ((m : ℝ) + 1)⁻¹ * I oneH :=
    fun m ↦ by
    set ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (Nat.cast_add_one_pos m)
    let g : H := ⟨fun ω ↦ max ((u.val k - ε • oneH).val ω) 0,
      hlat.posPart_mem (H.sub_mem (u.val k).property (H.smul_mem ε h1))⟩
    have hg_tendsto : ∀ ω : Ω, Tendsto (fun n ↦ max (g.val ω - (v.val n).val ω) 0) atTop (𝓝 0) := by
      intro ω; have hg_eval : g.val ω = max ((u.val k).val ω - ε) 0 := by simp [g, oneH]
      rcases le_or_gt ((u.val k).val ω) ε with hle | hgt
      · have hzero : ∀ n : ℕ, max (g.val ω - (v.val n).val ω) 0 = 0 := fun n ↦ by
          rw [hg_eval, max_eq_right (sub_nonpos.mpr hle), zero_sub]
          exact max_eq_right (neg_nonpos.mpr (v.property.2 n ω))
        simpa only [hzero] using tendsto_const_nhds
      · have hsub_pos : 0 < (u.val k).val ω - ε := sub_pos.mpr hgt
        obtain ⟨N, hN⟩ := lt_iSup_iff.mp
          (((ENNReal.ofReal_lt_ofReal_iff (hε.trans hgt)).mpr (sub_lt_self _ hε)).trans_le
            ((le_iSup (fun n ↦ ENNReal.ofReal ((u.val n).val ω)) k).trans (huv ω)))
        have hN_real := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hsub_pos.le).mp hN
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hvn : g.val ω ≤ (v.val n).val ω := by
          rw [hg_eval, max_eq_left hsub_pos.le]; exact hN_real.le.trans (v.property.1 hn ω)
        exact (max_eq_right (sub_nonpos.mpr hvn)).symm
    have hIg_le : I g ≤ (upLimInt I v).toReal := (ENNReal.ofReal_le_iff_le_toReal hv_top).mp
      (hdaniell.ofReal_apply_le_iSup hlat v.property.1 v.property.2 hg_tendsto)
    have huk_le : u.val k ≤ g + ε • oneH := fun ω ↦ by
      change (u.val k).val ω ≤ max ((u.val k).val ω - ε * 1) 0 + ε * 1
      linarith [le_max_left ((u.val k).val ω - ε * 1) 0]
    have hIuk : I (u.val k) ≤ I g + ε * I oneH := by
      simpa only [map_add, PositiveLinearMap.map_smul_of_tower, smul_eq_mul] using
        OrderHomClass.mono I huk_le
    linarith
  have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * I oneH) atTop (𝓝 0) := by
    simpa only [one_div, zero_mul] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (I oneH)
  exact ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add h0)
    (Eventually.of_forall hbound)

private noncomputable def daniellOuterMeasure (H : Submodule ℝ (Ω → ℝ)) (I : H →ₚ[ℝ] ℝ) :
    OuterMeasure Ω where
  measureOf S := ⨅ (u : UpSeq H) (_ : ∀ ω ∈ S, 1 ≤ upLimFun u ω), upLimInt I u
  empty := le_antisymm (iInf₂_le_of_le ⟨fun _ ↦ 0, monotone_const, fun _ ↦ le_rfl⟩
    (fun _ hω ↦ False.elim hω) (by simp [upLimInt])) zero_le
  mono hS := le_iInf₂ fun u hu ↦ iInf₂_le u fun ω hω ↦ hu ω (hS hω)
  iUnion_nat A _ := by
    let raw : Set Ω → ℝ≥0∞ :=
      fun S ↦ ⨅ (u : UpSeq H) (_ : ∀ ω ∈ S, 1 ≤ upLimFun u ω), upLimInt I u
    change raw (⋃ i, A i) ≤ ∑' i, raw (A i)
    by_cases htop : ∃ j : ℕ, raw (A j) = ⊤
    · obtain ⟨j, hj⟩ := htop; exact le_top.trans (hj ▸ le_tsum (fun i ↦ raw (A i)) j)
    push Not at htop
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_sum⟩ :=
      ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.mpr hε.ne') ℕ
    have hex : ∀ j : ℕ, ∃ u : UpSeq H, (∀ ω ∈ A j, 1 ≤ upLimFun u ω) ∧
        upLimInt I u ≤ raw (A j) + (δ j : ℝ≥0∞) := fun j ↦ by
      obtain ⟨u, hu_lt⟩ := iInf_lt_iff.mp
        (ENNReal.lt_add_right (htop j) (ENNReal.coe_pos.mpr (hδ_pos j)).ne')
      obtain ⟨hu_cov, hu_val⟩ := iInf_lt_iff.mp hu_lt; exact ⟨u, hu_cov, hu_val.le⟩
    choose u hu_cov hu_le using hex
    let W : UpSeq H := ⟨fun N ↦ ∑ j ∈ Finset.range (N + 1), (u j).val N,
      ⟨fun N M hNM ω ↦ by
        rw [coe_finset_sum_apply, coe_finset_sum_apply]
        exact (Finset.sum_le_sum fun j _ ↦ (u j).property.1 hNM ω).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hNM))
            fun j _ _ ↦ (u j).property.2 M ω),
      fun N ω ↦ by rw [coe_finset_sum_apply]; exact Finset.sum_nonneg fun j _ ↦
          (u j).property.2 N ω⟩⟩
    have hW_cov : ∀ ω ∈ ⋃ j, A j, 1 ≤ upLimFun W ω := fun ω hω ↦ by
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hω
      refine (hu_cov j₀ ω hj₀).trans (iSup_le fun n ↦ ?_)
      let N := max j₀ n
      have hle_real : ((u j₀).val n).val ω ≤ (W.val N).val ω := by
        dsimp only [W]; rw [coe_finset_sum_apply]
        exact ((u j₀).property.1 (le_max_right j₀ n) ω).trans (Finset.single_le_sum
          (fun j _ ↦ (u j).property.2 N ω)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_left j₀ n))))
      exact (ENNReal.ofReal_le_ofReal hle_real).trans
        (le_iSup (fun k ↦ ENNReal.ofReal ((W.val k).val ω)) N)
    refine iInf₂_le_of_le W hW_cov ?_
    calc upLimInt I W ≤ ∑' j : ℕ, upLimInt I (u j) := iSup_le fun N ↦ by
          have hIN : ENNReal.ofReal (I (W.val N)) =
              ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal (I ((u j).val N)) := by
            simp only [W, map_sum]
            exact ENNReal.ofReal_sum_of_nonneg fun j _ ↦ I.map_nonneg ((u j).property.2 N)
          rw [hIN]; exact (Finset.sum_le_sum fun j _ ↦
            le_iSup (fun k ↦ ENNReal.ofReal (I ((u j).val k))) N).trans
            (sum_le_tsum (Finset.range (N + 1)))
      _ ≤ ∑' j : ℕ, (raw (A j) + (δ j : ℝ≥0∞)) := tsum_le_tsum hu_le
      _ = (∑' j : ℕ, raw (A j)) + ∑' j : ℕ, (δ j : ℝ≥0∞) := tsum_add
      _ ≤ (∑' j : ℕ, raw (A j)) + ε := by gcongr

private def daniellRamp (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H) (f : H) (a : ℝ)
    (m : ℕ) : H :=
  ⟨fun ω ↦ min (1 : ℝ) (((m : ℝ) + 1) * max (f.val ω - a) 0), by
    have hdiff : (fun ω ↦ f.val ω - a) ∈ H := by
      simpa [Pi.sub_def, Pi.smul_def] using H.sub_mem f.property (H.smul_mem a h1)
    have hscaled : (fun ω ↦ ((m : ℝ) + 1) * max (f.val ω - a) 0) ∈ H := by
      simpa [Pi.smul_def] using H.smul_mem ((m : ℝ) + 1) (hlat.posPart_mem hdiff)
    simpa only [min_comm] using hlat.min_const_mem h1 hscaled 1⟩

private lemma daniellRamp_nonneg (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H) (f : H)
    (a : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ (daniellRamp h1 hlat f a m).val ω :=
  le_min zero_le_one (mul_nonneg (Nat.cast_add_one_pos m).le (le_max_right _ 0))

private lemma daniellRamp_mono (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H) (f : H)
    (a : ℝ) : Monotone (daniellRamp h1 hlat f a) :=
  fun _ _ hm _ ↦ min_le_min_left 1
    (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr hm) 1) (le_max_right _ 0))

private lemma daniellRamp_eq_zero_of_le (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) {a : ℝ} {ω : Ω} (h : f.val ω ≤ a) (m : ℕ) :
    (daniellRamp h1 hlat f a m).val ω = 0 := by
  simp only [daniellRamp, max_eq_right (sub_nonpos.mpr h), mul_zero, min_eq_right zero_le_one]

private lemma exists_daniellRamp_eq_one_of_lt (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) {a : ℝ} {ω : Ω} (h : a < f.val ω) :
    ∃ M : ℕ, ∀ m ≥ M, (daniellRamp h1 hlat f a m).val ω = 1 := by
  have hpos : 0 < f.val ω - a := sub_pos.mpr h
  obtain ⟨M, hM⟩ := exists_nat_gt (f.val ω - a)⁻¹
  refine ⟨M, fun m hm ↦ min_eq_left ?_⟩; rw [max_eq_left hpos.le]
  have hM' : (f.val ω - a)⁻¹ ≤ (m : ℝ) + 1 :=
    hM.le.trans ((Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right zero_le_one))
  exact (inv_mul_cancel₀ hpos.ne').symm.le.trans (mul_le_mul_of_nonneg_right hM' hpos.le)

private lemma daniellRamp_upLimFun (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) (a : ℝ) (ω : Ω) :
    upLimFun ⟨daniellRamp h1 hlat f a, daniellRamp_mono h1 hlat f a,
      fun m ↦ daniellRamp_nonneg h1 hlat f a m⟩ ω = {ω' : Ω | a < f.val ω'}.indicator 1 ω := by
  by_cases h : a < f.val ω
  · have hmem : ω ∈ {ω' : Ω | a < f.val ω'} := h
    rw [indicator_of_mem hmem, Pi.one_apply]
    obtain ⟨M, hM⟩ := exists_daniellRamp_eq_one_of_lt h1 hlat f h
    exact le_antisymm (iSup_le fun m ↦ ENNReal.ofReal_le_one.mpr (min_le_left 1 _))
      (le_iSup_of_le M (by simp [hM M le_rfl]))
  · have hnmem : ω ∉ {ω' : Ω | a < f.val ω'} := h
    rw [indicator_of_notMem hnmem]
    simp [upLimFun, daniellRamp_eq_zero_of_le h1 hlat f (not_lt.mp h)]

private lemma isCaratheodory_daniellOuterMeasure_setOf_lt (h1 : (1 : Ω → ℝ) ∈ H)
    (hlat : IsVectorSublattice H) {I : H →ₚ[ℝ] ℝ} (f : H) (a : ℝ) :
    (daniellOuterMeasure H I).IsCaratheodory {ω : Ω | a < f.val ω} := by
  set E : Set Ω := {ω : Ω | a < f.val ω}
  rw [OuterMeasure.isCaratheodory_iff_le']; intro T; refine le_iInf₂ fun u hu ↦ ?_
  let u' : UpSeq H :=
    ⟨fun n ↦ ⟨fun ω ↦ min ((u.val n).val ω) 1, hlat.min_const_mem h1 (u.val n).property 1⟩,
    ⟨fun _ _ hn ω ↦ min_le_min_right 1 (u.property.1 hn ω),
      fun n ω ↦ le_min (u.property.2 n ω) zero_le_one⟩⟩
  have hu'_int : upLimInt I u' ≤ upLimInt I u :=
    iSup_mono fun n ↦ ENNReal.ofReal_le_ofReal (OrderHomClass.mono I fun _ ↦ min_le_left _ _)
  have hu'_cov : ∀ ω ∈ T, 1 ≤ upLimFun u' ω := fun ω hω ↦ by
    have hmono_ofReal : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
    calc (1 : ℝ≥0∞) = 1 ⊓ 1 := (inf_idem 1).symm
      _ ≤ upLimFun u ω ⊓ 1 := inf_le_inf_right 1 (hu ω hω)
      _ = ⨆ n : ℕ, (ENNReal.ofReal ((u.val n).val ω) ⊓ 1) := iSup_inf_eq _ _
      _ = upLimFun u' ω := iSup_congr fun n ↦ by
          dsimp only [u']; rw [hmono_ofReal.map_min, ENNReal.ofReal_one]
  let φ := daniellRamp h1 hlat f a
  let v : ℕ → UpSeq H := fun k ↦
    ⟨fun n ↦ ⟨fun ω ↦ min ((u'.val n).val ω) ((φ k).val ω),
      hlat.min_mem (u'.val n).property (φ k).property⟩,
      ⟨fun _ _ hn ω ↦ min_le_min_right _ (u'.property.1 hn ω),
        fun n ω ↦ le_min (u'.property.2 n ω) (daniellRamp_nonneg h1 hlat f a k ω)⟩⟩
  let w : ℕ → UpSeq H := fun k ↦
    ⟨fun n ↦ ⟨fun ω ↦ max ((u'.val n).val ω - (φ k).val ω) 0,
      hlat.posPart_mem (H.sub_mem (u'.val n).property (φ k).property)⟩,
      ⟨fun _ _ hn ω ↦ max_le_max_right 0 (sub_le_sub_right (u'.property.1 hn ω) _),
        fun _ _ ↦ le_max_right _ 0⟩⟩
  have hvw_add : ∀ k : ℕ, upLimInt I (v k) + upLimInt I (w k) = upLimInt I u' := fun k ↦ by
    have hpt : ∀ n : ℕ, (v k).val n + (w k).val n = u'.val n := fun n ↦ by
      ext ω; change min ((u'.val n).val ω) ((φ k).val ω) + max ((u'.val n).val ω - (φ k).val ω) 0 =
        (u'.val n).val ω
      rcases le_total ((u'.val n).val ω) ((φ k).val ω) with hle | hge
      · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
      · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge), add_sub_cancel]
    simp only [upLimInt]
    rw [← iSup_add_of_monotone
      (fun _ _ hn ↦ ENNReal.ofReal_le_ofReal (OrderHomClass.mono I ((v k).property.1 hn)))
      (fun _ _ hn ↦ ENNReal.ofReal_le_ofReal (OrderHomClass.mono I ((w k).property.1 hn)))]
    exact iSup_congr fun n ↦ by rw [← hpt n, map_add,
      ENNReal.ofReal_add (I.map_nonneg ((v k).property.2 n)) (I.map_nonneg ((w k).property.2 n))]
  have hw_cov : ∀ k : ℕ, daniellOuterMeasure H I (T \ E) ≤ upLimInt I (w k) := fun k ↦ by
    refine iInf₂_le_of_le (w k) ?_ le_rfl; rintro ω ⟨hωT, hωE⟩
    have hφ0 : (φ k).val ω = 0 := daniellRamp_eq_zero_of_le h1 hlat f (not_lt.mp hωE) k
    have heq : upLimFun (w k) ω = upLimFun u' ω := iSup_congr fun n ↦ by
      congr 1; dsimp only [w]
      have hu'0 : 0 ≤ (u'.val n).val ω := u'.property.2 n ω
      rw [hφ0, sub_zero, max_eq_left hu'0]
    exact heq ▸ hu'_cov ω hωT
  let diag : UpSeq H := ⟨fun k ↦ (v k).val k,
    ⟨fun _ _ hk ω ↦ min_le_min (u'.property.1 hk ω) (daniellRamp_mono h1 hlat f a hk ω),
      fun k ω ↦ (v k).property.2 k ω⟩⟩
  have hdiag_cov : daniellOuterMeasure H I (T ∩ E) ≤ upLimInt I diag := by
    refine iInf₂_le_of_le diag ?_ le_rfl; rintro ω ⟨hωT, hωE⟩
    obtain ⟨M, hM⟩ := exists_daniellRamp_eq_one_of_lt h1 hlat f hωE
    refine (hu'_cov ω hωT).trans (iSup_le fun n ↦ ?_)
    let K := max n M
    have hK_eq : (diag.val K).val ω = (u'.val K).val ω := by
      change min ((u'.val K).val ω) ((φ K).val ω) = (u'.val K).val ω
      rw [hM K (le_max_right n M)]; exact min_eq_left (min_le_right _ 1)
    exact (ENNReal.ofReal_le_ofReal (u'.property.1 (le_max_left n M) ω)).trans
      (hK_eq ▸ le_iSup (fun k ↦ ENNReal.ofReal ((diag.val k).val ω)) K)
  calc daniellOuterMeasure H I (T ∩ E) + daniellOuterMeasure H I (T \ E)
    _ ≤ upLimInt I diag + daniellOuterMeasure H I (T \ E) := add_le_add hdiag_cov le_rfl
    _ = ⨆ k : ℕ, (ENNReal.ofReal (I (diag.val k)) + daniellOuterMeasure H I (T \ E)) := by
        rw [upLimInt, ENNReal.iSup_add]
    _ ≤ upLimInt I u' := iSup_le fun k ↦
        (add_le_add (le_iSup (fun n ↦ ENNReal.ofReal (I ((v k).val n))) k) (hw_cov k)).trans_eq
          (hvw_add k)
    _ ≤ upLimInt I u := hu'_int

private lemma latticeGeneratedMeasurableSpace_le_caratheodory (h1 : (1 : Ω → ℝ) ∈ H)
    (hlat : IsVectorSublattice H) (I : H →ₚ[ℝ] ℝ) :
    latticeGeneratedMeasurableSpace H ≤ (daniellOuterMeasure H I).caratheodory := by
  rw [latticeGeneratedMeasurableSpace_def]; refine iSup_le fun f ↦ ?_
  rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioi,
    MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact isCaratheodory_daniellOuterMeasure_setOf_lt h1 hlat f a

private noncomputable def daniellMeasure (H : Submodule ℝ (Ω → ℝ)) (h1 : (1 : Ω → ℝ) ∈ H)
    (hlat : IsVectorSublattice H) (I : H →ₚ[ℝ] ℝ) :
    @Measure Ω (latticeGeneratedMeasurableSpace H) :=
  @OuterMeasure.toMeasure Ω (latticeGeneratedMeasurableSpace H) (daniellOuterMeasure H I)
    (latticeGeneratedMeasurableSpace_le_caratheodory h1 hlat I)

private lemma daniellMeasure_setOf_lt (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    {I : H →ₚ[ℝ] ℝ} (hdaniell : IsDaniellIntegral H I) (f : H) (a : ℝ) :
    daniellMeasure H h1 hlat I {ω : Ω | a < f.val ω} =
      ⨆ m : ℕ, ENNReal.ofReal (I (daniellRamp h1 hlat f a m)) := by
  have hmeas : MeasurableSet[latticeGeneratedMeasurableSpace H] {ω : Ω | a < f.val ω} :=
    (measurable_coe_latticeGeneratedMeasurableSpace H f) measurableSet_Ioi
  rw [daniellMeasure, @toMeasure_apply Ω (latticeGeneratedMeasurableSpace H)
    (daniellOuterMeasure H I) (latticeGeneratedMeasurableSpace_le_caratheodory h1 hlat I) _ hmeas]
  let φSeq : UpSeq H := ⟨daniellRamp h1 hlat f a, daniellRamp_mono h1 hlat f a,
    fun m ↦ daniellRamp_nonneg h1 hlat f a m⟩
  refine le_antisymm (iInf₂_le_of_le φSeq (fun ω hω ↦ by
    rw [daniellRamp_upLimFun, indicator_of_mem hω, Pi.one_apply]) le_rfl)
    (le_iInf₂ fun u hu ↦ ?_)
  change upLimInt I φSeq ≤ upLimInt I u
  refine upLimInt_le_of_upLimFun_le h1 hlat hdaniell fun ω ↦ ?_
  rw [daniellRamp_upLimFun]
  by_cases hω : ω ∈ {ω' : Ω | a < f.val ω'}
  · rw [indicator_of_mem hω, Pi.one_apply]; exact hu ω hω
  · rw [indicator_of_notMem hω]; exact zero_le

private noncomputable def dyadicRampSum (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) (n m : ℕ) : H :=
  ∑ k ∈ Finset.range (4 ^ n), (((2 : ℝ)⁻¹) ^ n) • daniellRamp h1 hlat f (dyadicStep n k) m

private lemma dyadicRampSum_apply (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) (n m : ℕ) (ω : Ω) : (dyadicRampSum h1 hlat f n m).val ω =
      ∑ k ∈ Finset.range (4 ^ n),
        ((2 : ℝ)⁻¹) ^ n * (daniellRamp h1 hlat f (dyadicStep n k) m).val ω := by
  rw [dyadicRampSum, coe_finset_sum_apply]; rfl

private lemma dyadicSimple_eq_iSup (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) (n : ℕ) (ω : Ω) :
    dyadicSimple f.val n ω = ⨆ m : ℕ, ENNReal.ofReal ((dyadicRampSum h1 hlat f n m).val ω) := by
  have hterm : ∀ k ∈ Finset.range (4 ^ n),
      ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) * {ω' : Ω | dyadicStep n k < f.val ω'}.indicator 1 ω =
        ⨆ m : ℕ, ENNReal.ofReal
          (((2 : ℝ)⁻¹) ^ n * (daniellRamp h1 hlat f (dyadicStep n k) m).val ω) := fun k _ ↦ by
    rw [← daniellRamp_upLimFun h1 hlat f (dyadicStep n k) ω, upLimFun, ENNReal.mul_iSup]
    exact iSup_congr fun m ↦ (ENNReal.ofReal_mul (inv_two_pow_pos n).le).symm
  rw [dyadicSimple, Finset.sum_congr rfl hterm, finset_sum_iSup_of_monotone (Finset.range (4 ^ n))
    (F := fun k m ↦ ENNReal.ofReal
      (((2 : ℝ)⁻¹) ^ n * (daniellRamp h1 hlat f (dyadicStep n k) m).val ω))
    fun k _ _ _ hm ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (daniellRamp_mono h1 hlat f _ hm ω) (inv_two_pow_pos n).le)]
  exact iSup_congr fun m ↦ by rw [dyadicRampSum_apply, ENNReal.ofReal_sum_of_nonneg fun k _ ↦
    mul_nonneg (inv_two_pow_pos n).le (daniellRamp_nonneg h1 hlat f _ m ω)]

private lemma dyadicRampSum_mono_left (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (f : H) (n m : ℕ) : dyadicRampSum h1 hlat f n m ≤ dyadicRampSum h1 hlat f (n + 1) m :=
  fun ω ↦ by
    rw [dyadicRampSum_apply, dyadicRampSum_apply]
    let term : ℕ → ℝ := fun j ↦
      ((2 : ℝ)⁻¹) ^ (n + 1) * (daniellRamp h1 hlat f (dyadicStep (n + 1) j) m).val ω
    have hpair : ∀ k ∈ Finset.range (4 ^ n),
        ((2 : ℝ)⁻¹) ^ n * (daniellRamp h1 hlat f (dyadicStep n k) m).val ω ≤
          term (2 * k) + term (2 * k + 1) := fun k _ ↦ by
      have ht1 : dyadicStep (n + 1) (2 * k + 1) = dyadicStep n k := by
        simp only [dyadicStep, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, pow_succ]
        ring
      have ht0 : dyadicStep (n + 1) (2 * k) ≤ dyadicStep n k := by
        rw [← ht1]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) (inv_two_pow_pos _).le
      have hhalf : ((2 : ℝ)⁻¹) ^ n = ((2 : ℝ)⁻¹) ^ (n + 1) + ((2 : ℝ)⁻¹) ^ (n + 1) := by
        rw [pow_succ]; ring
      dsimp only [term]; rw [hhalf, right_distrib, ht1]
      exact add_le_add (mul_le_mul_of_nonneg_left (min_le_min_left 1 (mul_le_mul_of_nonneg_left
        (max_le_max_right 0 (sub_le_sub_left ht0 (f.val ω))) (Nat.cast_add_one_pos m).le))
        (inv_two_pow_pos (n + 1)).le) le_rfl
    exact (Finset.sum_le_sum hpair).trans ((sum_range_two_mul (4 ^ n) term).symm.trans_le
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by rw [pow_succ]; omega))
        fun _ _ _ ↦ mul_nonneg (inv_two_pow_pos (n + 1)).le (daniellRamp_nonneg h1 hlat f _ m ω)))

private lemma dyadicSimple_le_ofReal {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (n : ℕ) (ω : Ω) :
    dyadicSimple f n ω ≤ ENNReal.ofReal (f ω) := by
  classical
  let A := (Finset.range (4 ^ n)).filter fun k ↦ dyadicStep n k < f ω
  have two_r_pos : (0 : ℝ) < 2 := two_pos
  have hA_sub : A ⊆ Finset.range ⌊f ω * (2 : ℝ) ^ n⌋₊ := fun k hk ↦ by
    obtain ⟨_, hk_lt⟩ := Finset.mem_filter.mp hk
    have hmul := mul_lt_mul_of_pos_right hk_lt (pow_pos two_r_pos n)
    rw [dyadicStep, mul_inv_two_pow] at hmul
    exact Finset.mem_range.mpr (Nat.lt_of_succ_le (Nat.le_floor (by push_cast; exact hmul.le)))
  have hterm : ∀ k ∈ Finset.range (4 ^ n),
      ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) * {ω' : Ω | dyadicStep n k < f ω'}.indicator 1 ω =
        if dyadicStep n k < f ω then ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) else 0 := fun k _ ↦ by
    split_ifs with hk
    · have hmem : ω ∈ {ω' : Ω | dyadicStep n k < f ω'} := hk
      rw [indicator_of_mem hmem, Pi.one_apply, mul_one]
    · have hnmem : ω ∉ {ω' : Ω | dyadicStep n k < f ω'} := hk
      rw [indicator_of_notMem hnmem, mul_zero]
  rw [dyadicSimple, Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Finset.card_le_card hA_sub).trans_eq (Finset.card_range _)))
    (inv_two_pow_pos n).le).trans ((mul_le_mul_of_nonneg_right
    (Nat.floor_le (mul_nonneg (hf ω) (pow_pos two_r_pos n).le)) (inv_two_pow_pos n).le).trans_eq
    (mul_two_pow_inv (f ω) n)))

private lemma ofReal_le_iSup_dyadicRampSum_diag (h1 : (1 : Ω → ℝ) ∈ H)
    (hlat : IsVectorSublattice H) (f : H) (ω : Ω) :
    ENNReal.ofReal (f.val ω) ≤ ⨆ n : ℕ, ENNReal.ofReal ((dyadicRampSum h1 hlat f n n).val ω) := by
  set Z : ℝ≥0∞ := ⨆ n : ℕ, ENNReal.ofReal ((dyadicRampSum h1 hlat f n n).val ω)
  by_cases hZ : Z = ⊤
  · exact hZ ▸ le_top
  refine (ENNReal.ofReal_le_iff_le_toReal hZ).mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rcases le_or_gt (f.val ω) ε with hle | hgt
  · linarith [ENNReal.toReal_nonneg (a := Z)]
  let c : ℝ := f.val ω - ε; have hc_pos : 0 < c := sub_pos.mpr hgt
  let δ : ℝ := ε / 2; have hδ2_pos : 0 < δ / 2 := half_pos (half_pos hε)
  have two_r_pos : (0 : ℝ) < 2 := two_pos
  have h2pow : ∀ m : ℕ, (m : ℝ) < (2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ k ih =>
      push_cast; rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (δ / 2)⁻¹ (f.val ω))
  have hn_lt_pow : (n : ℝ) < (2 : ℝ) ^ n := h2pow n
  have hpow_inv : ((2 : ℝ)⁻¹) ^ n < δ / 2 := by
    have hinv_lt : (δ / 2)⁻¹ < (2 : ℝ) ^ n := ((le_max_left _ _).trans_lt hn).trans hn_lt_pow
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hinv_lt hδ2_pos)
      (inv_two_pow_pos n)
    rwa [mul_inv_cancel₀ hδ2_pos.ne', one_mul, mul_two_pow_inv] at hmul
  have hf_le_pow : f.val ω ≤ (2 : ℝ) ^ n := (((le_max_right _ _).trans_lt hn).trans hn_lt_pow).le
  have hslope : 1 ≤ ((n : ℝ) + 1) * (δ / 2) := by
    have hn_le : (δ / 2)⁻¹ ≤ (n : ℝ) + 1 :=
      ((le_max_left _ _).trans_lt hn).le.trans (le_add_of_nonneg_right zero_le_one)
    exact (inv_mul_cancel₀ hδ2_pos.ne').symm.le.trans (mul_le_mul_of_nonneg_right hn_le hδ2_pos.le)
  let K : ℕ := ⌈c * (2 : ℝ) ^ n⌉₊
  have hK_scaled : (K : ℝ) * ((2 : ℝ)⁻¹) ^ n < f.val ω - δ / 2 := by
    have hceil := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (mul_nonneg hc_pos.le (pow_pos two_r_pos n).le)) (inv_two_pow_pos n)
    rw [right_distrib, mul_two_pow_inv, one_mul] at hceil
    linarith [show c = f.val ω - ε from rfl, show δ = ε / 2 from rfl]
  have hK_le_4n : K ≤ 4 ^ n := by
    have hmul := mul_lt_mul_of_pos_right
      (show (K : ℝ) * ((2 : ℝ)⁻¹) ^ n < (2 : ℝ) ^ n by linarith) (pow_pos two_r_pos n)
    rw [mul_inv_two_pow, ← mul_pow] at hmul; norm_num at hmul
    exact Nat.le_of_lt (by exact_mod_cast hmul)
  have hramp_one : ∀ k ∈ Finset.range K,
      (daniellRamp h1 hlat f (dyadicStep n k) n).val ω = 1 := fun k hk ↦ by
    have hk_le : dyadicStep n k ≤ (K : ℝ) * ((2 : ℝ)⁻¹) ^ n := mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)) (inv_two_pow_pos n).le
    have hgap : δ / 2 ≤ f.val ω - dyadicStep n k := by linarith
    refine min_eq_left ?_; rw [max_eq_left (hδ2_pos.le.trans hgap)]
    exact hslope.trans (mul_le_mul_of_nonneg_left hgap (Nat.cast_add_one_pos n).le)
  have hc_le_gnn : c ≤ (dyadicRampSum h1 hlat f n n).val ω := by
    rw [dyadicRampSum_apply]
    calc c = c * (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n := (mul_two_pow_inv c n).symm
      _ ≤ (K : ℝ) * ((2 : ℝ)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_right (Nat.le_ceil _) (inv_two_pow_pos n).le
      _ = ∑ k ∈ Finset.range K,
            ((2 : ℝ)⁻¹) ^ n * (daniellRamp h1 hlat f (dyadicStep n k) n).val ω := by
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [hramp_one k hk, mul_one], Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range (4 ^ n),
          ((2 : ℝ)⁻¹) ^ n * (daniellRamp h1 hlat f (dyadicStep n k) n).val ω :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK_le_4n)
            fun _ _ _ ↦ mul_nonneg (inv_two_pow_pos n).le (daniellRamp_nonneg h1 hlat f _ _ ω)
  have hgnn_le_Z : (dyadicRampSum h1 hlat f n n).val ω ≤ Z.toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hZ).mp
      (le_iSup (fun m ↦ ENNReal.ofReal ((dyadicRampSum h1 hlat f m m).val ω)) n)
  linarith [show c = f.val ω - ε from rfl]

private lemma lintegral_ofReal_eq_aux [mΩ : MeasurableSpace Ω]
    (hmΩ : mΩ = latticeGeneratedMeasurableSpace H) (h1 : (1 : Ω → ℝ) ∈ H)
    (hlat : IsVectorSublattice H) {I : H →ₚ[ℝ] ℝ} (hdaniell : IsDaniellIntegral H I)
    (μ : Measure Ω) (hμ : ∀ (g : H) (a : ℝ), μ {ω : Ω | a < g.val ω} =
      ⨆ m : ℕ, ENNReal.ofReal (I (daniellRamp h1 hlat g a m)))
    {f : H} (hf : 0 ≤ f) : ∫⁻ ω, ENNReal.ofReal (f.val ω) ∂μ = ENNReal.ofReal (I f) := by
  have hg_nonneg : ∀ n m, 0 ≤ dyadicRampSum h1 hlat f n m := fun n m ω ↦ by
    rw [dyadicRampSum_apply]
    exact Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (inv_two_pow_pos n).le (daniellRamp_nonneg h1 hlat f _ m ω)
  have hg_mono_m : ∀ n, Monotone (dyadicRampSum h1 hlat f n) := fun n _ _ hm ω ↦ by
    rw [dyadicRampSum_apply, dyadicRampSum_apply]
    exact Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (daniellRamp_mono h1 hlat f _ hm ω) (inv_two_pow_pos n).le
  have hS_mono : Monotone (dyadicSimple f.val) := monotone_nat_of_le_succ fun n ω ↦ by
    rw [dyadicSimple_eq_iSup h1 hlat f n ω, dyadicSimple_eq_iSup h1 hlat f (n + 1) ω]
    exact iSup_mono fun m ↦ ENNReal.ofReal_le_ofReal (dyadicRampSum_mono_left h1 hlat f n m ω)
  have hg_diag_mono : Monotone (fun n ↦ dyadicRampSum h1 hlat f n n) :=
    monotone_nat_of_le_succ fun n ↦
      (dyadicRampSum_mono_left h1 hlat f n n).trans (hg_mono_m (n + 1) (Nat.le_succ n))
  have hE_meas : ∀ n k : ℕ, MeasurableSet {ω : Ω | dyadicStep n k < f.val ω} :=
    fun _ _ ↦ hmΩ ▸ (measurable_coe_latticeGeneratedMeasurableSpace H f) measurableSet_Ioi
  have hS_meas : ∀ n, Measurable (dyadicSimple f.val n) := fun n ↦ by
    unfold dyadicSimple
    exact Finset.measurable_sum _ fun k _ ↦ (measurable_const.indicator (hE_meas n k)).const_mul _
  have hS_iSup : ∀ ω : Ω, (⨆ n : ℕ, dyadicSimple f.val n ω) = ENNReal.ofReal (f.val ω) := fun ω ↦
    le_antisymm (iSup_le fun n ↦ dyadicSimple_le_ofReal hf n ω)
      ((ofReal_le_iSup_dyadicRampSum_diag h1 hlat f ω).trans (iSup_mono fun n ↦ by
        rw [dyadicSimple_eq_iSup h1 hlat f n ω]
        exact le_iSup (fun m ↦ ENNReal.ofReal ((dyadicRampSum h1 hlat f n m).val ω)) n))
  have hlintegral_Sn : ∀ n : ℕ, ∫⁻ ω, dyadicSimple f.val n ω ∂μ =
      ⨆ m : ℕ, ENNReal.ofReal (I (dyadicRampSum h1 hlat f n m)) := fun n ↦ by
    unfold dyadicSimple
    rw [lintegral_finsetSum (Finset.range (4 ^ n))
      (f := fun k ω ↦ ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) *
        {ω' : Ω | dyadicStep n k < f.val ω'}.indicator 1 ω)
      fun k _ ↦ (measurable_const.indicator (hE_meas n k)).const_mul _]
    have hterm : ∀ k ∈ Finset.range (4 ^ n),
        (∫⁻ ω, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n) *
          {ω' : Ω | dyadicStep n k < f.val ω'}.indicator 1 ω ∂μ) =
          ⨆ m : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ n *
            I (daniellRamp h1 hlat f (dyadicStep n k) m)) := fun k _ ↦ by
      rw [lintegral_const_mul _ (measurable_one.indicator (hE_meas n k)),
        lintegral_indicator_one (hE_meas n k), hμ f _, ENNReal.mul_iSup]
      exact iSup_congr fun m ↦ (ENNReal.ofReal_mul (inv_two_pow_pos n).le).symm
    rw [Finset.sum_congr rfl hterm, finset_sum_iSup_of_monotone (Finset.range (4 ^ n))
      (F := fun k m ↦ ENNReal.ofReal
        (((2 : ℝ)⁻¹) ^ n * I (daniellRamp h1 hlat f (dyadicStep n k) m)))
      fun k _ _ _ hm ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (OrderHomClass.mono I (daniellRamp_mono h1 hlat f _ hm)) (inv_two_pow_pos n).le)]
    refine iSup_congr fun m ↦ ?_
    simp only [dyadicRampSum, map_sum, PositiveLinearMap.map_smul_of_tower, smul_eq_mul]
    exact (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
      mul_nonneg (inv_two_pow_pos n).le (I.map_nonneg (daniellRamp_nonneg h1 hlat f _ m))).symm
  rw [lintegral_congr fun ω ↦ (hS_iSup ω).symm, lintegral_iSup hS_meas hS_mono,
    iSup_congr hlintegral_Sn]
  have hgm_le_f : ∀ n m, dyadicRampSum h1 hlat f n m ≤ f := fun n m ω ↦ by
    have hle : ENNReal.ofReal ((dyadicRampSum h1 hlat f n m).val ω) ≤ dyadicSimple f.val n ω := by
      rw [dyadicSimple_eq_iSup h1 hlat f n ω]
      exact le_iSup (fun k ↦ ENNReal.ofReal ((dyadicRampSum h1 hlat f n k).val ω)) m
    exact (ENNReal.ofReal_le_ofReal_iff (hf ω)).mp (hle.trans (dyadicSimple_le_ofReal hf n ω))
  refine le_antisymm
    (iSup_le fun n ↦ iSup_le fun m ↦ ENNReal.ofReal_le_ofReal (OrderHomClass.mono I (hgm_le_f n m)))
    ?_
  let fUp : UpSeq H := ⟨fun _ ↦ f, monotone_const, fun _ ↦ hf⟩
  let gDiagUp : UpSeq H :=
    ⟨fun n ↦ dyadicRampSum h1 hlat f n n, hg_diag_mono, fun n ↦ hg_nonneg n n⟩
  have hIf_le : ENNReal.ofReal (I f) ≤ upLimInt I gDiagUp := by
    have hf_lim : upLimInt I fUp = ENNReal.ofReal (I f) := by simp [upLimInt, fUp]
    rw [← hf_lim]; refine upLimInt_le_of_upLimFun_le h1 hlat hdaniell fun ω ↦ ?_
    simpa only [upLimFun, fUp, ciSup_const] using ofReal_le_iSup_dyadicRampSum_diag h1 hlat f ω
  exact hIf_le.trans (iSup_mono fun n ↦
    le_iSup (fun m ↦ ENNReal.ofReal (I (dyadicRampSum h1 hlat f n m))) n)

private lemma integrable_and_integral_aux [mΩ : MeasurableSpace Ω]
    (hmΩ : mΩ = latticeGeneratedMeasurableSpace H) (hlat : IsVectorSublattice H) (I : H →ₚ[ℝ] ℝ)
    (μ : Measure Ω)
    (hlint : ∀ g : H, 0 ≤ g → ∫⁻ ω, ENNReal.ofReal (g.val ω) ∂μ = ENNReal.ofReal (I g))
    (f : H) : Integrable f.val μ ∧ ∫ ω, f.val ω ∂μ = I f := by
  have hint_nonneg : ∀ g : H, 0 ≤ g → Integrable g.val μ ∧ ∫ ω, g.val ω ∂μ = I g := fun g hg ↦ by
    have hg_ae : AEStronglyMeasurable g.val μ :=
      (hmΩ ▸ measurable_coe_latticeGeneratedMeasurableSpace H g).aestronglyMeasurable
    have hfin : HasFiniteIntegral g.val μ := by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ hg), hlint g hg]; exact ENNReal.ofReal_lt_top
    exact ⟨⟨hg_ae, hfin⟩, by rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ hg) hg_ae,
      hlint g hg, ENNReal.toReal_ofReal (I.map_nonneg hg)]⟩
  let fPos : H := ⟨fun ω ↦ max (f.val ω) 0, hlat.posPart_mem f.property⟩
  let fNeg : H := ⟨fun ω ↦ max (-f.val ω) 0, hlat.negPart_mem f.property⟩
  obtain ⟨hint_pos, hval_pos⟩ := hint_nonneg fPos fun _ ↦ le_max_right _ 0
  obtain ⟨hint_neg, hval_neg⟩ := hint_nonneg fNeg fun _ ↦ le_max_right _ 0
  have hf_decomp : f = fPos - fNeg := by
    ext ω; change f.val ω = max (f.val ω) 0 - max (-f.val ω) 0
    rcases le_total 0 (f.val ω) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hf_fun : f.val = fPos.val - fNeg.val := congrArg Subtype.val hf_decomp
  refine ⟨hf_fun ▸ hint_pos.sub hint_neg, ?_⟩
  rw [hf_fun, Pi.sub_def, integral_sub hint_pos hint_neg, hval_pos, hval_neg, hf_decomp, map_sub]

private def superlevelCyl (l : List (H × ℝ)) : Set Ω :=
  l.foldr (fun p acc ↦ {ω : Ω | p.2 < p.1.val ω} ∩ acc) univ

private lemma superlevelCyl_append (l₁ l₂ : List (H × ℝ)) :
    superlevelCyl (l₁ ++ l₂) = superlevelCyl l₁ ∩ superlevelCyl l₂ := by
  induction l₁ with
  | nil => simp [superlevelCyl]
  | cons p l₁ ih =>
    simp only [List.cons_append, superlevelCyl, List.foldr_cons] at ih ⊢; rw [ih, inter_assoc]

private def superlevelCylRamp (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H) :
    List (H × ℝ) → ℕ → H
  | [], _ => ⟨1, h1⟩
  | p :: l, m =>
    ⟨fun ω ↦ min ((daniellRamp h1 hlat p.1 p.2 m).val ω) ((superlevelCylRamp h1 hlat l m).val ω),
      hlat.min_mem (daniellRamp h1 hlat p.1 p.2 m).property
          (superlevelCylRamp h1 hlat l m).property⟩

private lemma superlevelCylRamp_props (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H)
    (l : List (H × ℝ)) :
    (∀ m ω, 0 ≤ (superlevelCylRamp h1 hlat l m).val ω) ∧ Monotone (superlevelCylRamp h1 hlat l) ∧
    (∀ ω, (⨆ m : ℕ, ENNReal.ofReal ((superlevelCylRamp h1 hlat l m).val ω)) =
      (superlevelCyl l).indicator 1 ω) := by
  induction l with
  | nil =>
    exact ⟨fun _ _ ↦ zero_le_one, monotone_const,
      fun _ ↦ by simp [superlevelCyl, superlevelCylRamp]⟩
  | cons p l ih =>
    obtain ⟨h0, hmono, hiSup⟩ := ih
    refine ⟨fun m ω ↦ le_min (daniellRamp_nonneg h1 hlat p.1 p.2 m ω) (h0 m ω),
      fun _ _ hm ω ↦ min_le_min (daniellRamp_mono h1 hlat p.1 p.2 hm ω) (hmono hm ω), fun ω ↦ ?_⟩
    have hmono_ofReal : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
    have hmin : ∀ m : ℕ, ENNReal.ofReal ((superlevelCylRamp h1 hlat (p :: l) m).val ω) =
        ENNReal.ofReal ((daniellRamp h1 hlat p.1 p.2 m).val ω) ⊓
          ENNReal.ofReal ((superlevelCylRamp h1 hlat l m).val ω) := fun m ↦ hmono_ofReal.map_min
    have hramp := daniellRamp_upLimFun h1 hlat p.1 p.2 ω
    dsimp only [upLimFun] at hramp
    rw [iSup_congr hmin, iSup_inf_of_monotone
      (fun _ _ hm ↦ ENNReal.ofReal_le_ofReal (daniellRamp_mono h1 hlat p.1 p.2 hm ω))
      (fun _ _ hm ↦ ENNReal.ofReal_le_ofReal (hmono hm ω)), hramp, hiSup]
    change ({ω' : Ω | p.2 < p.1.val ω'}.indicator 1 ω) ⊓ ((superlevelCyl l).indicator 1 ω) =
      ({ω' : Ω | p.2 < p.1.val ω'} ∩ superlevelCyl l).indicator 1 ω
    by_cases hp : ω ∈ {ω' : Ω | p.2 < p.1.val ω'}
    · by_cases hl : ω ∈ superlevelCyl l <;> simp [hp, hl]
    · simp [hp]

private lemma measure_eq_aux [mΩ : MeasurableSpace Ω]
    (hmΩ : mΩ = latticeGeneratedMeasurableSpace H) (h1 : (1 : Ω → ℝ) ∈ H)
    (hlat : IsVectorSublattice H) (I : H →ₚ[ℝ] ℝ) {μ ν : Measure Ω} [IsFiniteMeasure μ]
    (hμ : ∀ f : H, Integrable f.val μ ∧ ∫ ω, f.val ω ∂μ = I f)
    (hν : ∀ f : H, Integrable f.val ν ∧ ∫ ω, f.val ω ∂ν = I f) : μ = ν := by
  have hm_gen : mΩ = MeasurableSpace.generateFrom (range (superlevelCyl (H := H))) := by
    rw [hmΩ, latticeGeneratedMeasurableSpace_def]
    refine le_antisymm (iSup_le fun f ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Ioi,
        MeasurableSpace.comap_generateFrom]
      refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨[(f, a)], inter_univ _⟩
    · rintro _ ⟨l, rfl⟩
      induction l with
      | nil => exact @MeasurableSet.univ Ω (⨆ f : H, MeasurableSpace.comap f.val inferInstance)
      | cons p _ ih =>
        exact ((measurable_coe_latticeGeneratedMeasurableSpace H p.1) measurableSet_Ioi).inter ih
  have hpi : IsPiSystem (range (superlevelCyl (H := H))) := by
    rintro _ ⟨l₁, rfl⟩ _ ⟨l₂, rfl⟩ _; exact ⟨l₁ ++ l₂, superlevelCyl_append l₁ l₂⟩
  have hcyl_eval : ∀ (ρ : Measure Ω), (∀ f : H, Integrable f.val ρ ∧ ∫ ω, f.val ω ∂ρ = I f) →
      ∀ l : List (H × ℝ),
        ρ (superlevelCyl l) = ⨆ m : ℕ, ENNReal.ofReal (I (superlevelCylRamp h1 hlat l m)) := by
    intro ρ hρ l
    obtain ⟨h0, hmono, hiSup⟩ := superlevelCylRamp_props h1 hlat l
    have hcyl_meas : MeasurableSet (superlevelCyl l) :=
      hm_gen ▸ MeasurableSpace.measurableSet_generateFrom ⟨l, rfl⟩
    have hramp_meas : ∀ m : ℕ, Measurable (fun ω ↦
        ENNReal.ofReal ((superlevelCylRamp h1 hlat l m).val ω)) := fun m ↦
      ENNReal.measurable_ofReal.comp
        (hmΩ ▸ measurable_coe_latticeGeneratedMeasurableSpace H (superlevelCylRamp h1 hlat l m))
    calc ρ (superlevelCyl l) = ∫⁻ ω, (superlevelCyl l).indicator 1 ω ∂ρ :=
          (lintegral_indicator_one hcyl_meas).symm
      _ = ⨆ m : ℕ, ∫⁻ ω, ENNReal.ofReal ((superlevelCylRamp h1 hlat l m).val ω) ∂ρ := by
          rw [lintegral_congr fun ω ↦ (hiSup ω).symm]
          exact lintegral_iSup hramp_meas fun _ _ hm ω ↦ ENNReal.ofReal_le_ofReal (hmono hm ω)
      _ = ⨆ m : ℕ, ENNReal.ofReal (I (superlevelCylRamp h1 hlat l m)) := iSup_congr fun m ↦ by
          let gm := superlevelCylRamp h1 hlat l m
          rw [← ofReal_integral_eq_lintegral_ofReal (hρ gm).1 (ae_of_all ρ (h0 m)), (hρ gm).2]
  have hon_cyl : ∀ s ∈ range (superlevelCyl (H := H)), μ s = ν s := by
    rintro _ ⟨l, rfl⟩; rw [hcyl_eval μ hμ l, hcyl_eval ν hν l]
  exact ext_of_generate_finite (range (superlevelCyl (H := H))) hm_gen hpi hon_cyl
    (hon_cyl univ ⟨[], rfl⟩)

end PrivateHelpers

/-- Every measure $\mu$ on $(\Omega, \sigma(H))$ representing $I$ on a unital subspace $H$ has
total mass $\mu(\Omega) = \mathrm{ofReal}(I(1))$. -/
theorem measure_univ_of_integral_eq {H : Submodule ℝ (Ω → ℝ)} (h1 : (1 : Ω → ℝ) ∈ H)
    (I : H →ₚ[ℝ] ℝ) (μ : @Measure Ω (latticeGeneratedMeasurableSpace H))
    (hμ : ∀ f : H, Integrable f.val μ ∧ ∫ ω, f.val ω ∂μ = I f) :
    μ univ = ENNReal.ofReal (I ⟨1, h1⟩) := by
  let oneH : H := ⟨1, h1⟩
  have hlint := @ofReal_integral_eq_lintegral_ofReal Ω (latticeGeneratedMeasurableSpace H) μ
    oneH.val (hμ oneH).1 (ae_of_all μ fun _ ↦ zero_le_one)
  rw [(hμ oneH).2] at hlint; simpa [oneH] using hlint.symm

/-- **Unital Daniell–Stone Representation Theorem**: if $H \subseteq (\Omega \to \mathbb{R})$ is a
vector sublattice containing $(1 : \Omega \to \mathbb{R})$ and $I : H \to_p[\mathbb{R}] \mathbb{R}$
is a Daniell integral, then there exists a unique finite measure $\mu$ on $(\Omega, \sigma(H))$
such that every $f \in H$ is $\mu$-integrable and $\int_\Omega f \, d\mu = I(f)$. -/
theorem existsUnique_measure_of_isDaniellIntegral (H : Submodule ℝ (Ω → ℝ))
    (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H) (I : H →ₚ[ℝ] ℝ)
    (hdaniell : IsDaniellIntegral H I) :
    ∃! μ : @Measure Ω (latticeGeneratedMeasurableSpace H),
      IsFiniteMeasure μ ∧ ∀ f : H, Integrable f.val μ ∧ ∫ ω, f.val ω ∂μ = I f := by
  let μ := daniellMeasure H h1 hlat I
  have hlint : ∀ g : H, 0 ≤ g → ∫⁻ ω, ENNReal.ofReal (g.val ω) ∂μ = ENNReal.ofReal (I g) :=
    fun g hg ↦ @lintegral_ofReal_eq_aux Ω H (latticeGeneratedMeasurableSpace H) rfl h1 hlat I
      hdaniell μ (daniellMeasure_setOf_lt h1 hlat hdaniell) g hg
  have hrep : ∀ f : H, Integrable f.val μ ∧ ∫ ω, f.val ω ∂μ = I f :=
    @integrable_and_integral_aux Ω H (latticeGeneratedMeasurableSpace H) rfl hlat I μ hlint
  have hfin : IsFiniteMeasure μ := ⟨by
    rw [measure_univ_of_integral_eq h1 I μ hrep]; exact ENNReal.ofReal_lt_top⟩
  exact ⟨μ, ⟨hfin, hrep⟩, fun ν hν ↦
    (@measure_eq_aux Ω H (latticeGeneratedMeasurableSpace H) rfl h1 hlat I μ ν hfin hrep hν.2).symm⟩

/-- Any positive linear functional $I : H \to_p[\mathbb{R}] \mathbb{R}$ taking a nonzero value
forces the underlying carrier $\Omega$ to be nonempty. -/
theorem nonempty_of_apply_ne_zero {H : Submodule ℝ (Ω → ℝ)} (I : H →ₚ[ℝ] ℝ) {f : H}
    (hf : I f ≠ 0) : Nonempty Ω := by
  by_contra h_empty; have : IsEmpty Ω := not_nonempty_iff.mp h_empty
  have hf0 : f = 0 := Subtype.ext (Subsingleton.elim f.val 0)
  exact hf (by rw [hf0, map_zero])

/-- **Probability Daniell–Stone Representation Theorem**: if $H \subseteq (\Omega \to \mathbb{R})$
is a vector sublattice containing $(1 : \Omega \to \mathbb{R})$ and $I : H \to_p[\mathbb{R}]
\mathbb{R}$ is a Daniell integral satisfying $I(1) = 1$ (with no `Nonempty Ω` assumption required),
then there exists a unique probability measure $P$ on $(\Omega, \sigma(H))$ such that every $f \in
H$ is $P$-integrable and $\int_\Omega f \, dP = I(f)$. -/
theorem existsUnique_probabilityMeasure_of_isDaniellIntegral (H : Submodule ℝ (Ω → ℝ))
    (h1 : (1 : Ω → ℝ) ∈ H) (hlat : IsVectorSublattice H) (I : H →ₚ[ℝ] ℝ)
    (hdaniell : IsDaniellIntegral H I) (hI1 : I ⟨1, h1⟩ = 1) :
    ∃! P : @Measure Ω (latticeGeneratedMeasurableSpace H),
      IsProbabilityMeasure P ∧ ∀ f : H, Integrable f.val P ∧ ∫ ω, f.val ω ∂P = I f := by
  obtain ⟨P, ⟨_, hP_int⟩, hP_uniq⟩ := existsUnique_measure_of_isDaniellIntegral H h1 hlat I hdaniell
  have hP_prob : IsProbabilityMeasure P := @IsProbabilityMeasure.mk Ω
    (latticeGeneratedMeasurableSpace H) P
    (by rw [measure_univ_of_integral_eq h1 I P hP_int, hI1, ENNReal.ofReal_one])
  refine ⟨P, ⟨hP_prob, hP_int⟩, fun Q ⟨hQ_prob, hQ_int⟩ ↦ hP_uniq Q ⟨⟨by
    rw [@measure_univ Ω (latticeGeneratedMeasurableSpace H) Q hQ_prob]
    exact ENNReal.one_lt_top⟩, hQ_int⟩⟩

end UnitalDaniellStone

section BoundedMeasurableWitness

variable {Ω : Type*}

/-- The $\mathbb{R}$-submodule $B_b(\Omega, m_0) \subseteq (\Omega \to \mathbb{R})$ of bounded
$m_0$-measurable functions on $(\Omega, m_0)$. -/
def boundedMeasurableSubmodule (m₀ : MeasurableSpace Ω) : Submodule ℝ (Ω → ℝ) where
  carrier := {f : Ω → ℝ | Measurable[m₀] f ∧ ∃ C : ℝ, ∀ ω : Ω, |f ω| ≤ C}
  zero_mem' := ⟨@measurable_const ℝ Ω _ m₀ 0, 0, fun _ ↦ by simp⟩
  add_mem' := by
    intro f g hf hg; obtain ⟨hf_m, Cf, hCf⟩ := hf; obtain ⟨hg_m, Cg, hCg⟩ := hg
    exact ⟨hf_m.add hg_m, Cf + Cg,
      fun ω ↦ (abs_add_le (f ω) (g ω)).trans (add_le_add (hCf ω) (hCg ω))⟩
  smul_mem' := by
    intro c f hf; obtain ⟨hf_m, Cf, hCf⟩ := hf
    refine ⟨hf_m.const_mul c, |c| * Cf, fun ω ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (hCf ω) (abs_nonneg c)

theorem boundedMeasurableSubmodule_def (m₀ : MeasurableSpace Ω) :
    (boundedMeasurableSubmodule m₀ : Set (Ω → ℝ)) =
      {f : Ω → ℝ | Measurable[m₀] f ∧ ∃ C : ℝ, ∀ ω : Ω, |f ω| ≤ C} := by rfl

@[grind =]
theorem mem_boundedMeasurableSubmodule_iff {m₀ : MeasurableSpace Ω} {f : Ω → ℝ} :
    f ∈ boundedMeasurableSubmodule m₀ ↔ Measurable[m₀] f ∧ ∃ C : ℝ, ∀ ω : Ω, |f ω| ≤ C := by rfl

/-- The constant function $(1 : \Omega \to \mathbb{R})$ belongs to `boundedMeasurableSubmodule`. -/
theorem one_mem_boundedMeasurableSubmodule (m₀ : MeasurableSpace Ω) :
    (1 : Ω → ℝ) ∈ boundedMeasurableSubmodule m₀ := by
  exact ⟨@measurable_const ℝ Ω _ m₀ 1, 1, fun _ ↦ by simp⟩

/-- `PaperLib.MeasureTheory.boundedMeasurableSubmodule` is a vector sublattice of
$\Omega \to \mathbb{R}$. -/
theorem isVectorSublattice_boundedMeasurableSubmodule (m₀ : MeasurableSpace Ω) :
    IsVectorSublattice (boundedMeasurableSubmodule m₀) := by
  intro f hf; obtain ⟨hf_m, C, hC⟩ := hf
  exact ⟨continuous_abs.measurable.comp hf_m, C, fun ω ↦ by simpa [Pi.abs_apply] using hC ω⟩

/-- The $\sigma$-algebra generated by `boundedMeasurableSubmodule m₀` is contained in $m_0$. -/
theorem latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule_le (m₀ : MeasurableSpace Ω) :
    latticeGeneratedMeasurableSpace (boundedMeasurableSubmodule m₀) ≤ m₀ := by
  exact latticeGeneratedMeasurableSpace_le_iff.mpr fun f ↦ f.property.1

/-- The $\sigma$-algebra generated by `boundedMeasurableSubmodule m₀` equals $m_0$. -/
@[simp, grind =]
theorem latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule (m₀ : MeasurableSpace Ω) :
    latticeGeneratedMeasurableSpace (boundedMeasurableSubmodule m₀) = m₀ := by
  refine le_antisymm (latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule_le m₀) ?_
  intro s hs; let ind : Ω → ℝ := s.indicator 1
  have hind_mem : ind ∈ boundedMeasurableSubmodule m₀ := ⟨(@measurable_const ℝ Ω _ m₀ 1).indicator
    hs, 1, fun ω ↦ by by_cases hω : ω ∈ s <;> simp [ind, hω]⟩
  have hs_eq : s = ind ⁻¹' Ioi (0 : ℝ) := by ext ω; by_cases hω : ω ∈ s <;> simp [ind, hω]
  exact hs_eq ▸ (measurable_of_mem_latticeGeneratedMeasurableSpace hind_mem) measurableSet_Ioi

/-- Every bounded $m_0$-measurable function is integrable under any finite measure $\mu$. -/
theorem integrable_of_mem_boundedMeasurableSubmodule [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : f ∈ boundedMeasurableSubmodule m₀) : Integrable f μ := by
  obtain ⟨hf_m, C, hC⟩ := hf
  exact ⟨hf_m.aestronglyMeasurable,
    .of_bounded (ae_of_all μ fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω)⟩

/-- The positive linear integration functional $f \mapsto \int_\Omega f \, d\mu$ on
`PaperLib.MeasureTheory.boundedMeasurableSubmodule` associated to a finite measure $\mu$. -/
noncomputable def boundedMeasurableIntegral [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] : boundedMeasurableSubmodule m₀ →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ ∫ ω, f.val ω ∂μ
      map_add' := fun f g ↦ integral_add (integrable_of_mem_boundedMeasurableSubmodule μ f.property)
        (integrable_of_mem_boundedMeasurableSubmodule μ g.property)
      map_smul' := fun _ _ ↦ by simp [integral_const_mul] }
    (fun _ hf ↦ integral_nonneg hf)

theorem boundedMeasurableIntegral_def [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] : (boundedMeasurableIntegral μ : boundedMeasurableSubmodule m₀ → ℝ) =
      fun f ↦ ∫ ω, f.val ω ∂μ := by rfl

@[simp, grind =]
theorem boundedMeasurableIntegral_apply [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (f : boundedMeasurableSubmodule m₀) :
    boundedMeasurableIntegral μ f = ∫ ω, f.val ω ∂μ := by rfl

/-- Normalization `boundedMeasurableIntegral P ⟨1, _⟩ = 1` for a probability measure `P`. -/
theorem boundedMeasurableIntegral_one [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    boundedMeasurableIntegral P ⟨1, one_mem_boundedMeasurableSubmodule m₀⟩ = 1 := by
  simp [boundedMeasurableIntegral_apply]

/-- For any finite measure $\mu$ on $(\Omega, m_0)$,
`PaperLib.MeasureTheory.boundedMeasurableIntegral` is a Daniell integral on
`PaperLib.MeasureTheory.boundedMeasurableSubmodule`. -/
theorem isDaniellIntegral_boundedMeasurableIntegral [m₀ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    IsDaniellIntegral (boundedMeasurableSubmodule m₀) (boundedMeasurableIntegral μ) := by
  intro u hu_anti hu_lim
  have hu_nonneg : ∀ n ω, 0 ≤ (u n).val ω := fun n ω ↦
    le_of_tendsto (hu_lim ω) (eventually_ge_atTop n |>.mono fun _ hk ↦ hu_anti hk ω)
  have hbound : ∀ n, ∀ᵐ ω ∂μ, ‖(u n).val ω‖ ≤ (u 0).val ω := fun n ↦ ae_of_all μ fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu_nonneg n ω)]; exact hu_anti (Nat.zero_le n) ω
  simpa only [boundedMeasurableIntegral_apply, integral_zero] using
    tendsto_integral_of_dominated_convergence (u 0).val (fun n ↦
        (u n).property.1.aestronglyMeasurable)
      (integrable_of_mem_boundedMeasurableSubmodule μ (u 0).property) hbound (ae_of_all μ hu_lim)

/-- For any probability measure $P$ on $(\Omega, m_0)$, the trimmed measure `P.trim ...` on
`latticeGeneratedMeasurableSpace (boundedMeasurableSubmodule m₀)` is a probability measure
representing `PaperLib.MeasureTheory.boundedMeasurableIntegral`. -/
theorem integral_trim_boundedMeasurableSubmodule [m₀ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsProbabilityMeasure
        (P.trim (latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule_le m₀)) ∧
      ∀ f : boundedMeasurableSubmodule m₀,
        Integrable f.val
          (P.trim (latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule_le m₀)) ∧
        ∫ ω, f.val ω ∂(P.trim (latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule_le m₀)) =
          boundedMeasurableIntegral P f := by
  have hle := latticeGeneratedMeasurableSpace_boundedMeasurableSubmodule_le m₀
  refine ⟨@IsProbabilityMeasure.mk Ω _ (P.trim hle) (by
    rw [trim_measurableSet_eq hle (@MeasurableSet.univ Ω _), measure_univ]), fun f ↦ ?_⟩
  have hf_sm := (measurable_coe_latticeGeneratedMeasurableSpace _ f).stronglyMeasurable
  exact ⟨(integrable_of_mem_boundedMeasurableSubmodule P f.property).trim hle hf_sm,
    (integral_trim hle hf_sm).symm⟩

end BoundedMeasurableWitness

section ConvergentSeqCounterexample

/-- The $\mathbb{R}$-submodule $H_{\mathrm{conv}} \subseteq (\mathbb{N} \to \mathbb{R})$ of
convergent real sequences. -/
@[expose]
def convergentSeqSubmodule : Submodule ℝ (ℕ → ℝ) where
  carrier := {x : ℕ → ℝ | ∃ L : ℝ, Tendsto x atTop (𝓝 L)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    intro _ _ hx hy; obtain ⟨L₁, h₁⟩ := hx; obtain ⟨L₂, h₂⟩ := hy; exact ⟨L₁ + L₂, h₁.add h₂⟩
  smul_mem' := by intro c _ hx; obtain ⟨L, h⟩ := hx; exact ⟨c * L, h.const_mul c⟩

theorem convergentSeqSubmodule_def :
    (convergentSeqSubmodule : Set (ℕ → ℝ)) = {x : ℕ → ℝ | ∃ L : ℝ, Tendsto x atTop (𝓝 L)} := by rfl

@[grind =]
theorem mem_convergentSeqSubmodule_iff {x : ℕ → ℝ} :
    x ∈ convergentSeqSubmodule ↔ ∃ L : ℝ, Tendsto x atTop (𝓝 L) := by rfl

/-- The constant sequence $(1 : \mathbb{N} \to \mathbb{R})$ belongs to `convergentSeqSubmodule`. -/
theorem one_mem_convergentSeqSubmodule : (1 : ℕ → ℝ) ∈ convergentSeqSubmodule := by
  exact ⟨1, tendsto_const_nhds⟩

/-- `PaperLib.MeasureTheory.convergentSeqSubmodule` is a vector sublattice of
$\mathbb{N} \to \mathbb{R}$. -/
theorem isVectorSublattice_convergentSeqSubmodule : IsVectorSublattice convergentSeqSubmodule := by
  intro _ hx; obtain ⟨L, hL⟩ := hx; exact ⟨|L|, hL.abs⟩

/-- The positive linear limit functional $I_{\mathrm{lim}} : H_{\mathrm{conv}} \to_p[\mathbb{R}]
\mathbb{R}$ sending each convergent sequence $x : \mathbb{N} \to \mathbb{R}$ to its limit. -/
noncomputable def seqLimitFunctional : convergentSeqSubmodule →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ x.property.choose
      map_add' := fun x y ↦ tendsto_nhds_unique (x + y).property.choose_spec
        (x.property.choose_spec.add y.property.choose_spec)
      map_smul' := fun c x ↦ tendsto_nhds_unique (c • x).property.choose_spec
        (x.property.choose_spec.const_mul c) }
    (fun x hx ↦ ge_of_tendsto x.property.choose_spec (Eventually.of_forall hx))

theorem seqLimitFunctional_def :
    (seqLimitFunctional : convergentSeqSubmodule → ℝ) = fun x ↦ x.property.choose := by rfl

/-- Every $x \in H_{\mathrm{conv}}$ converges along `atTop` to `seqLimitFunctional x`. -/
theorem tendsto_seqLimitFunctional (x : convergentSeqSubmodule) :
    Tendsto x.val atTop (𝓝 (seqLimitFunctional x)) := by exact x.property.choose_spec

theorem seqLimitFunctional_eq_iff {x : convergentSeqSubmodule} {L : ℝ} :
    seqLimitFunctional x = L ↔ Tendsto x.val atTop (𝓝 L) :=
  ⟨fun h ↦ h ▸ tendsto_seqLimitFunctional x, tendsto_nhds_unique (tendsto_seqLimitFunctional x)⟩

@[simp, grind =]
theorem seqLimitFunctional_one : seqLimitFunctional ⟨1, one_mem_convergentSeqSubmodule⟩ = 1 :=
  seqLimitFunctional_eq_iff.mpr tendsto_const_nhds

@[simp, grind =]
theorem latticeGeneratedMeasurableSpace_convergentSeqSubmodule :
    latticeGeneratedMeasurableSpace convergentSeqSubmodule = ⊤ := by
  refine eq_top_iff.mpr fun s _ ↦ ?_
  have hsingle : ∀ k : ℕ,
      MeasurableSet[latticeGeneratedMeasurableSpace convergentSeqSubmodule] ({k} : Set ℕ) := by
    intro k; let δ : ℕ → ℝ := ({k} : Set ℕ).indicator 1
    have hδ_mem : δ ∈ convergentSeqSubmodule := ⟨0, tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hne : n ≠ k := by omega
      simp [δ, hne])⟩
    have hk_eq : ({k} : Set ℕ) = δ ⁻¹' Ioi (0 : ℝ) := by
      ext n; by_cases h : n = k <;> simp [δ, h]
    exact hk_eq ▸ (measurable_of_mem_latticeGeneratedMeasurableSpace hδ_mem) measurableSet_Ioi
  have hs_eq : s = ⋃ k : ℕ, ⋃ (_ : k ∈ s), ({k} : Set ℕ) := by ext n; simp
  exact hs_eq ▸ @MeasurableSet.iUnion ℕ _ (latticeGeneratedMeasurableSpace convergentSeqSubmodule)
    _ _ fun k ↦ @MeasurableSet.iUnion ℕ _ (latticeGeneratedMeasurableSpace convergentSeqSubmodule)
    _ _ fun _ ↦ hsingle k

/-- **Sharpness of Daniell continuity**: `PaperLib.MeasureTheory.seqLimitFunctional` is *not* a
Daniell integral on `PaperLib.MeasureTheory.convergentSeqSubmodule`, as witnessed by tail indicators
$u_k = \mathbf{1}_{[k, \infty)}$. -/
theorem not_isDaniellIntegral_seqLimitFunctional :
    ¬ IsDaniellIntegral convergentSeqSubmodule seqLimitFunctional := by
  intro hdaniell
  have htail_lim : ∀ k : ℕ, Tendsto ((Ici k).indicator (1 : ℕ → ℝ)) atTop (𝓝 1) := fun k ↦
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop k] with n hn; simp [hn])
  let tail : ℕ → convergentSeqSubmodule := fun k ↦ ⟨(Ici k).indicator 1, 1, htail_lim k⟩
  have htail_anti : Antitone tail := fun _ _ hk n ↦
    indicator_le_indicator_of_subset (Ici_subset_Ici.mpr hk) (fun _ ↦ zero_le_one) n
  have htail_pt : ∀ n : ℕ, Tendsto (fun k ↦ (tail k).val n) atTop (𝓝 0) := fun n ↦
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (n + 1)] with k hk
      have hnk : ¬ k ≤ n := by omega
      simp [tail, hnk])
  have htail_int : ∀ k : ℕ, seqLimitFunctional (tail k) = 1 := fun k ↦
    seqLimitFunctional_eq_iff.mpr (htail_lim k)
  have hlim0 := hdaniell htail_anti htail_pt
  simp only [htail_int] at hlim0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim0)

/-- **Non-representability without Daniell continuity**: no countably additive measure $P$ on
$\mathbb{N}$ satisfies $\int_{\mathbb{N}} f \, dP = I_{\mathrm{lim}}(f)$ for all integrable
$f \in H_{\mathrm{conv}}$. -/
theorem not_exists_measure_integral_eq_seqLimitFunctional :
    ¬ ∃ P : Measure ℕ,
      ∀ f : convergentSeqSubmodule, Integrable f.val P ∧
        ∫ n, f.val n ∂P = seqLimitFunctional f := by
  rintro ⟨P, hP⟩
  have hP_univ : P univ = 1 := by
    have hlint := ofReal_integral_eq_lintegral_ofReal (hP ⟨1, one_mem_convergentSeqSubmodule⟩).1
      (ae_of_all P fun _ ↦ zero_le_one)
    rw [(hP ⟨1, one_mem_convergentSeqSubmodule⟩).2, seqLimitFunctional_one, ENNReal.ofReal_one]
      at hlint
    simpa using hlint.symm
  have hP_single : ∀ k : ℕ, P {k} = 0 := fun k ↦ by
    have hδ_lim : Tendsto (({k} : Set ℕ).indicator (1 : ℕ → ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        have hne : n ≠ k := by omega
        simp [hne])
    let δ : convergentSeqSubmodule := ⟨({k} : Set ℕ).indicator 1, 0, hδ_lim⟩
    have hlint := ofReal_integral_eq_lintegral_ofReal (hP δ).1
      (ae_of_all P fun n ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) n)
    rw [(hP δ).2, seqLimitFunctional_eq_iff.mpr hδ_lim, ENNReal.ofReal_zero] at hlint
    have hind_eq : (fun n ↦ ENNReal.ofReal (δ.val n)) = ({k} : Set ℕ).indicator 1 := by
      ext n; by_cases h : n = k <;> simp [δ, h]
    rw [hind_eq, lintegral_indicator_one MeasurableSet.of_discrete] at hlint; exact hlint.symm
  have huniv : (univ : Set ℕ) = ⋃ k : ℕ, ({k} : Set ℕ) := by ext n; simp
  exact one_ne_zero (hP_univ.symm.trans (huniv ▸ measure_iUnion_null hP_single))

/-- Non-representability of `PaperLib.MeasureTheory.seqLimitFunctional` directly on
`latticeGeneratedMeasurableSpace convergentSeqSubmodule`. -/
theorem not_exists_latticeGenerated_measure_integral_eq_seqLimitFunctional :
    ¬ ∃ P : @Measure ℕ (latticeGeneratedMeasurableSpace convergentSeqSubmodule),
      ∀ f : convergentSeqSubmodule, Integrable f.val P ∧
        ∫ n, f.val n ∂P = seqLimitFunctional f := by
  have heq : latticeGeneratedMeasurableSpace convergentSeqSubmodule =
      (inferInstance : MeasurableSpace ℕ) := latticeGeneratedMeasurableSpace_convergentSeqSubmodule
  rw [heq]; exact not_exists_measure_integral_eq_seqLimitFunctional

end ConvergentSeqCounterexample

end PaperLib.MeasureTheory
