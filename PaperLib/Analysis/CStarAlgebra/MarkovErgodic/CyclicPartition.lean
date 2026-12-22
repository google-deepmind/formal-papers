module

public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.HereditaryIrreducible
public import Mathlib.Data.ZMod.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fagnola--Pellicer Cyclic Partitions and Peripheral Spectrum

This module develops partitions of unity of $*$-projections (`CStarAlgebra.IsProjPartitionOfUnity`),
$\Phi$-cyclic partitions (`LinearMap.IsCyclicProjPartition`), the peripheral period
`CStarAlgebra.peripheralPeriod`, peripheral unitary eigenvectors and cyclic peripheral spectrum,
Fagnola--Pellicer Proposition 4.1 and Theorem 4.3, the ergodic dichotomy for faithful-state-
preserving unital Schwarz maps, and an explicit non-abelian witness on $\mathcal{B}(\mathbb{C}^2)$
that is hereditarily irreducible of period $2$ and non-ergodic.

## Main declarations

- `CStarAlgebra.IsProjPartitionOfUnity`, `LinearMap.IsCyclicProjPartition`: partitions of unity of
  $*$-projections and $\Phi$-cyclic partitions.
- `CStarAlgebra.peripheralPeriod`,
  `LinearMap.IsSchwarzMap.exists_unitary_eigenvector_of_mem_spectrum`,
  `LinearMap.IsSchwarzMap.ker_sub_smul_eq_span_unitary`,
  `LinearMap.IsSchwarzMap.peripheralSpectrum_eq_range_exp`,
  `LinearMap.IsCyclicProjPartition.iff_forall_apply_eq`,
  `LinearMap.IsCyclicProjPartition.dvd_peripheralPeriod`,
  `LinearMap.IsSchwarzMap.exists_unitary_pow_eq_one_cyclicProjPartition`,
  `LinearMap.IsSchwarzMap.exists_cyclicProjPartition_of_two_le_peripheralPeriod`,
  `LinearMap.IsSchwarzMap.forall_tendsto_pow_iff_isHereditarilyIrreducible_and_not_exists_cyc`:
  peripheral unitary eigenvectors, cyclic peripheral spectrum, Fagnola--Pellicer cyclic partitions,
  and the ergodic dichotomy.
- `CStarAlgebra.swapDecoherenceChannel`, `CStarAlgebra.swapDecoherencePartition`: concrete
  non-abelian witness on $\mathcal{B}(\mathbb{C}^2)$ preserving
  `CStarAlgebra.normalizedTraceFinTwo`, which is a hereditarily irreducible unital Schwarz map of
  peripheral period $2$ and admits a $\Phi$-cyclic partition of period $2$.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra InnerProductSpace

/-! ### Partitions of unity and $\Phi$-cyclic partitions -/

namespace CStarAlgebra

section PartitionOfUnity

variable {A : Type*} [Ring A] [StarRing A]

/-- A family $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ ($d \ge 1$) of elements in $A$ is a
*partition of unity of $*$-projections* if each $p_i$ is a nonzero $*$-projection, distinct
projections are mutually orthogonal ($p_i p_j = 0$ for $i \neq j$), and
$\sum_{i \in \mathbb{Z}/d\mathbb{Z}} p_i = 1$. -/
def IsProjPartitionOfUnity {d : ℕ} [NeZero d] (p : ZMod d → A) : Prop :=
  (∀ i : ZMod d, IsStarProjection (p i)) ∧ (∀ i : ZMod d, p i ≠ 0) ∧
    Pairwise (fun i j : ZMod d ↦ p i * p j = 0) ∧ ∑ i : ZMod d, p i = 1

theorem isProjPartitionOfUnity_def {d : ℕ} [NeZero d] (p : ZMod d → A) :
    IsProjPartitionOfUnity p =
      ((∀ i : ZMod d, IsStarProjection (p i)) ∧ (∀ i : ZMod d, p i ≠ 0) ∧
        Pairwise (fun i j : ZMod d ↦ p i * p j = 0) ∧ ∑ i : ZMod d, p i = 1) :=
  rfl

theorem isProjPartitionOfUnity_iff {d : ℕ} [NeZero d] {p : ZMod d → A} :
    IsProjPartitionOfUnity p ↔
      (∀ i : ZMod d, IsStarProjection (p i)) ∧ (∀ i : ZMod d, p i ≠ 0) ∧
        Pairwise (fun i j : ZMod d ↦ p i * p j = 0) ∧ ∑ i : ZMod d, p i = 1 :=
  Iff.rfl

namespace IsProjPartitionOfUnity

theorem isStarProjection {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsProjPartitionOfUnity p)
    (i : ZMod d) : IsStarProjection (p i) :=
  hp.1 i

theorem ne_zero {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsProjPartitionOfUnity p)
    (i : ZMod d) : p i ≠ 0 :=
  hp.2.1 i

theorem mul_eq_zero {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsProjPartitionOfUnity p)
    {i j : ZMod d} (hij : i ≠ j) : p i * p j = 0 :=
  hp.2.2.1 hij

theorem sum_eq_one {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsProjPartitionOfUnity p) :
    ∑ i : ZMod d, p i = 1 :=
  hp.2.2.2

theorem mul_apply {d : ℕ} [NeZero d] {p : ZMod d → A} (hp : IsProjPartitionOfUnity p)
    (i j : ZMod d) [Decidable (i = j)] : p i * p j = if i = j then p i else 0 := by
  split_ifs with h
  · rw [h, (hp.isStarProjection j).isIdempotentElem.eq]
  · exact hp.mul_eq_zero h

theorem zero_eq_one_of_eq_one {p : ZMod 1 → A} (hp : IsProjPartitionOfUnity p) : p 0 = 1 := by
  have hsum := hp.sum_eq_one
  rw [Finset.sum_eq_single (0 : ZMod 1)] at hsum
  · exact hsum
  · intro b _ hb; exact False.elim (hb (Subsingleton.elim b 0))
  · intro h0; exact False.elim (h0 (Finset.mem_univ 0))

theorem ne_one_of_two_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ZMod d → A}
    (hp : IsProjPartitionOfUnity p) (i : ZMod d) : p i ≠ 1 := by
  intro h1
  have hj_ne : i + 1 ≠ i := by
    intro h
    have h10 : (1 : ZMod d) = 0 := by simpa using h
    have hval := congrArg ZMod.val h10
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    exact one_ne_zero hval
  have hmul := hp.mul_eq_zero hj_ne
  rw [h1, mul_one] at hmul
  exact hp.ne_zero (i + 1) hmul

theorem zero_ne_one_of_two_le {d : ℕ} [NeZero d] (hd : 2 ≤ d) {p : ZMod d → A}
    (hp : IsProjPartitionOfUnity p) : p 0 ≠ p 1 := by
  intro heq
  have h10 : (0 : ZMod d) ≠ 1 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at hval
    exact zero_ne_one hval
  have hmul := hp.mul_eq_zero h10
  rw [← heq, (hp.isStarProjection 0).isIdempotentElem.eq] at hmul
  exact hp.ne_zero 0 hmul

end IsProjPartitionOfUnity

end PartitionOfUnity

end CStarAlgebra

namespace LinearMap

section CyclicProjPartition

variable {A : Type*} [CStarAlgebra A]

/-- A partition of unity $(p_i)_{i \in \mathbb{Z}/d\mathbb{Z}}$ of $*$-projections is
*$\Phi$-cyclic* if $\Phi(p_i A p_i) \subseteq p_{i-1} A p_{i-1}$ for every
$i \in \mathbb{Z}/d\mathbb{Z}$. -/
def IsCyclicProjPartition (Φ : A →ₗ[ℂ] A) {d : ℕ} [NeZero d] (p : ZMod d → A) : Prop :=
  CStarAlgebra.IsProjPartitionOfUnity p ∧
    ∀ (i : ZMod d) (x : A), p i * x * p i = x → p (i - 1) * Φ x * p (i - 1) = Φ x

theorem isCyclicProjPartition_def (Φ : A →ₗ[ℂ] A) {d : ℕ} [NeZero d] (p : ZMod d → A) :
    Φ.IsCyclicProjPartition p =
      (CStarAlgebra.IsProjPartitionOfUnity p ∧
        ∀ (i : ZMod d) (x : A), p i * x * p i = x → p (i - 1) * Φ x * p (i - 1) = Φ x) :=
  rfl

theorem isCyclicProjPartition_iff (Φ : A →ₗ[ℂ] A) {d : ℕ} [NeZero d] (p : ZMod d → A) :
    Φ.IsCyclicProjPartition p ↔
      CStarAlgebra.IsProjPartitionOfUnity p ∧
        ∀ (i : ZMod d) (x : A), p i * x * p i = x → p (i - 1) * Φ x * p (i - 1) = Φ x :=
  Iff.rfl

theorem isCyclicProjPartition_iff_mapsTo_corner (Φ : A →ₗ[ℂ] A) {d : ℕ} [NeZero d]
    (p : ZMod d → A) :
    Φ.IsCyclicProjPartition p ↔
      ∃ hp : CStarAlgebra.IsProjPartitionOfUnity p,
        ∀ (i : ZMod d) (x : A), x ∈ (hp.isStarProjection i).corner →
          Φ x ∈ (hp.isStarProjection (i - 1)).corner := by
  refine ⟨fun ⟨hp, hcyc⟩ ↦ ⟨hp, fun i x hx ↦ ?_⟩, fun ⟨hp, hcyc⟩ ↦ ⟨hp, fun i x hx ↦ ?_⟩⟩
  · rw [(hp.isStarProjection (i - 1)).mem_corner_iff]
    exact hcyc i x ((hp.isStarProjection i).mem_corner_iff.mp hx)
  · rw [← (hp.isStarProjection (i - 1)).mem_corner_iff]
    exact hcyc i x ((hp.isStarProjection i).mem_corner_iff.mpr hx)

end CyclicProjPartition

end LinearMap

/-! ### Peripheral unitary eigenvectors and Fagnola--Pellicer cyclic partitions -/

namespace CStarAlgebra

/-- The *peripheral period* $d \coloneqq |\sigma(\Phi) \cap \mathbb{T}|$ of a linear endomorphism
$\Phi$ on $A$ (returning `0` if the peripheral spectrum is infinite, as per `Nat.card`). -/
noncomputable def peripheralPeriod {A : Type*} [AddCommGroup A] [Module ℂ A] (Φ : A →ₗ[ℂ] A) :
    ℕ :=
  Nat.card ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1)

theorem peripheralPeriod_def {A : Type*} [AddCommGroup A] [Module ℂ A] (Φ : A →ₗ[ℂ] A) :
    peripheralPeriod Φ = Nat.card ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) := rfl

end CStarAlgebra

namespace LinearMap

section CyclicPeripheral

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] [Nontrivial A] {φ : WeakDual ℂ A}

namespace IsSchwarzMap

omit [PartialOrder A] [StarOrderedRing A] [Nontrivial A] in
private lemma isUnit_of_mul_eq_one_fd {a b : A} (h : b * a = 1) : IsUnit a := by
  rw [← Algebra.lmul_isUnit_iff (R := ℂ), Module.End.isUnit_iff]
  have hinj : Function.Injective (Algebra.lmul ℂ A a) := fun x y hxy ↦ by
    have hmul : b * (a * x) = b * (a * y) := congrArg (b * ·) hxy
    rwa [← mul_assoc, ← mul_assoc, h, one_mul, one_mul] at hmul
  exact ⟨hinj, (Algebra.lmul ℂ A a).surjective_of_injective hinj⟩

private lemma exists_unitary_eigenvector_aux {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) {lam : ℂ} (hlam_spec : lam ∈ spectrum ℂ Φ)
    (hlam_norm : ‖lam‖ = 1) :
    ∃ u ∈ unitary A, Φ u = lam • u := by
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hlam_spec).exists_hasEigenvector
  have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have hfix : ∀ z : A, Φ z = z → ∃ c : ℂ, c • (1 : A) = z := fun z hz ↦ by
    have hz_ker : z ∈ LinearMap.ker (Φ - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hz, sub_self]
    rw [(hΦ.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap hfaith hinv).mp hIrr,
      LinearMap.mem_range] at hz_ker
    rcases hz_ker with ⟨c, rfl⟩
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  have hxx_fix : Φ (star x * x) = star x * x :=
    hΦ.map_star_mul_self_of_apply_eq_smul hfaith hinv hlam_norm hx.apply_eq_smul
  obtain ⟨c, hc⟩ := hfix (star x * x) hxx_fix
  have hφ_pos : 0 < (φ (star x * x)).re :=
    (WeakDual.isFaithful_iff_forall_nonneg_re_pos (WeakDual.isPositive_of_mem_stateSpace hφ)).mp
      hfaith (star x * x) (star_mul_self_nonneg x) (fun h0 ↦ hx0 (star_mul_self_eq_zero.mp h0))
  have hc_eq : c = φ (star x * x) := by
    have hval := congrArg φ hc
    rw [map_smul, TauCeti.map_one_of_mem_stateSpace hφ, smul_eq_mul, mul_one] at hval
    exact hval
  have hφ_nn : 0 ≤ φ (star x * x) :=
    TauCeti.map_nonneg_of_mem_stateSpace hφ (star_mul_self_nonneg x)
  have hc_real : c = ((c.re : ℝ) : ℂ) :=
    Complex.ext rfl (by rw [hc_eq]; exact (Complex.nonneg_iff.mp hφ_nn).2.symm)
  have hc_pos : 0 < c.re := by rwa [hc_eq]
  let s : ℝ := Real.sqrt c.re
  have hs_ne : s ≠ 0 := Real.sqrt_ne_zero'.mpr hc_pos
  have hs_sq : s * s = c.re := Real.mul_self_sqrt hc_pos.le
  let r : ℝ := s⁻¹
  let u : A := (r : ℂ) • x
  have hu_mul : star u * u = 1 := by
    have hrr : r * r * c.re = 1 := by
      dsimp [r]; rw [← hs_sq, ← mul_inv_rev, inv_mul_cancel₀ (mul_ne_zero hs_ne hs_ne)]
    have hcc : ((r * r : ℝ) : ℂ) • (c • (1 : A)) = ((r * r * c.re : ℝ) : ℂ) • (1 : A) := by
      rw [smul_smul]
      congr 1
      conv_lhs => rw [hc_real]
      exact (Complex.ofReal_mul (r * r) c.re).symm
    calc star u * u = ((r * r : ℝ) : ℂ) • (star x * x) := by
          simp only [u, star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc,
            mul_smul_comm, smul_smul]; push_cast; rfl
      _ = ((r * r : ℝ) : ℂ) • (c • (1 : A)) := by rw [← hc]
      _ = ((r * r * c.re : ℝ) : ℂ) • (1 : A) := hcc
      _ = 1 := by rw [hrr, Complex.ofReal_one, one_smul]
  refine ⟨u, (isUnit_of_mul_eq_one_fd hu_mul).mem_unitary_of_star_mul_self hu_mul, ?_⟩
  rw [show u = (r : ℂ) • x from rfl, map_smul, hx.apply_eq_smul, smul_comm]

/-- For a faithful-state-preserving hereditarily irreducible unital Schwarz map $\Phi$ in finite
dimension, every peripheral eigenvalue $\lambda \in \sigma(\Phi) \cap \mathbb{T}$ admits a unitary
eigenvector $u \in \mathcal{U}(A)$ with $\Phi(u) = \lambda u$. -/
theorem exists_unitary_eigenvector_of_mem_spectrum {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) {lam : ℂ} (hlam_spec : lam ∈ spectrum ℂ Φ)
    (hlam_norm : ‖lam‖ = 1) :
    ∃ u : unitary A, Φ (u : A) = lam • (u : A) := by
  obtain ⟨u, hu, heig⟩ :=
    hΦ.exists_unitary_eigenvector_aux hφ hfaith hinv hIrr hlam_spec hlam_norm
  exact ⟨⟨u, hu⟩, heig⟩

/-- Each peripheral eigenspace $\ker(\Phi - \lambda \mathrm{id}_A)$ ($\lambda \in \sigma(\Phi)
\cap \mathbb{T}$) of a hereditarily irreducible unital Schwarz map is $1$-dimensional and spanned
by any unitary $\lambda$-eigenvector $u$. -/
theorem ker_sub_smul_eq_span_unitary {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) {lam : ℂ} (hlam_norm : ‖lam‖ = 1) {u : unitary A}
    (hu : Φ (u : A) = lam • (u : A)) :
    LinearMap.ker (Φ - lam • LinearMap.id) = Submodule.span ℂ {(u : A)} := by
  refine le_antisymm (fun y hy ↦ ?_) ?_
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hy
    have hstar : Φ (star (u : A)) = star lam • star (u : A) := by
      rw [hΦ.map_star, hu, star_smul]
    have hmul_star : star lam * lam = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm,
        one_pow, Complex.ofReal_one]
    have hprod : Φ (star (u : A) * y) = star (u : A) * y := by
      rw [hΦ.map_mul_right_of_apply_eq_smul hfaith hinv (by simpa using hlam_norm) hstar y, hy,
        mul_smul_comm, smul_smul, hmul_star, one_smul]
    have hker1 : star (u : A) * y ∈ LinearMap.ker (Φ - LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hprod, sub_self]
    rw [(hΦ.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap hfaith hinv).mp hIrr,
      LinearMap.mem_range] at hker1
    rcases hker1 with ⟨c, hc⟩
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at hc
    have hus : (u : A) * star (u : A) = 1 := Unitary.mul_star_self_of_mem u.property
    have hy_eq : y = c • (u : A) := by
      calc y = ((u : A) * star (u : A)) * y := by rw [hus, one_mul]
        _ = (u : A) * (star (u : A) * y) := by rw [mul_assoc]
        _ = (u : A) * (c • (1 : A)) := by rw [← hc]
        _ = c • (u : A) := by rw [mul_smul_comm, mul_one]
    rw [hy_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton (u : A)))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, hu, sub_self]

omit [StarOrderedRing A] in
/-- Finiteness and bounds $1 \le d \le \dim A$ for the peripheral spectrum
$\sigma(\Phi) \cap \mathbb{T}$. -/
theorem finite_peripheralSpectrum {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap) :
    (spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1).Finite ∧
      1 ≤ CStarAlgebra.peripheralPeriod Φ ∧
      CStarAlgebra.peripheralPeriod Φ ≤ Module.finrank ℂ A := by
  have hfin : (spectrum ℂ Φ).Finite := Module.End.finite_spectrum Φ
  have hinter_fin : (spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1).Finite := hfin.inter_of_left _
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
    refine ⟨?_, by simp⟩
    have heig : Module.End.HasEigenvector Φ (1 : ℂ) (1 : A) := by
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul]
      exact ⟨hΦ.map_one, one_ne_zero⟩
    exact (Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum
  have hpos : 0 < CStarAlgebra.peripheralPeriod Φ := by
    rw [CStarAlgebra.peripheralPeriod_def]
    have : Finite ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) := hinter_fin.to_subtype
    have : Nonempty ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) := ⟨⟨1, h1_mem⟩⟩
    exact Nat.card_pos
  have hle : CStarAlgebra.peripheralPeriod Φ ≤ Module.finrank ℂ A := by
    have : Fintype ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) := hinter_fin.fintype
    let v : ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) → A := fun μ ↦
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr μ.property.1).exists_hasEigenvector.choose
    have hv_eig : ∀ μ : ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1),
        Module.End.HasEigenvector Φ (μ : ℂ) (v μ) := fun μ ↦
      (Module.End.hasEigenvalue_iff_mem_spectrum.mpr μ.property.1).exists_hasEigenvector.choose_spec
    have hli : LinearIndependent ℂ v :=
      Module.End.eigenvectors_linearIndependent Φ (spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) v hv_eig
    calc CStarAlgebra.peripheralPeriod Φ
        = Fintype.card ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) := by
          rw [CStarAlgebra.peripheralPeriod_def, Nat.card_eq_fintype_card]
      _ ≤ Module.finrank ℂ A := hli.fintype_card_le_finrank
  exact ⟨hinter_fin, hpos, hle⟩

private lemma peripheralSpectrum_mul_mem {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) {lam mu : ℂ}
    (hlam : lam ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1)
    (hmu : mu ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) :
    lam * mu ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
  have hlam_norm : ‖lam‖ = 1 := by simpa using hlam.2
  have hmu_norm : ‖mu‖ = 1 := by simpa using hmu.2
  obtain ⟨u, hu⟩ :=
    hΦ.exists_unitary_eigenvector_of_mem_spectrum hφ hfaith hinv hIrr hlam.1 hlam_norm
  obtain ⟨v, hv⟩ :=
    hΦ.exists_unitary_eigenvector_of_mem_spectrum hφ hfaith hinv hIrr hmu.1 hmu_norm
  have hprod : Φ ((u : A) * (v : A)) = (lam * mu) • ((u : A) * (v : A)) := by
    rw [hΦ.map_mul_right_of_apply_eq_smul hfaith hinv hlam_norm hu (v : A), hv,
      mul_smul_comm, smul_smul]
  have hne : (u : A) * (v : A) ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (fun z : A ↦ star (u : A) * z) h0
    rw [← mul_assoc, Unitary.coe_star_mul_self u, one_mul, mul_zero] at hmul
    have hmul2 := congrArg (fun z : A ↦ star (v : A) * z) hmul
    rw [Unitary.coe_star_mul_self v, mul_zero] at hmul2
    exact one_ne_zero hmul2
  have heig : Module.End.HasEigenvector Φ (lam * mu) ((u : A) * (v : A)) := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]; exact ⟨hprod, hne⟩
  refine ⟨(Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum, ?_⟩
  simp [hlam_norm, hmu_norm]

omit [Nontrivial A] in
private lemma peripheralSpectrum_star_mem {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) :
    lam⁻¹ ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
  have hlam_norm : ‖lam‖ = 1 := by simpa using hlam.2
  obtain ⟨x, hx⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hlam.1).exists_hasEigenvector
  have hx0 : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have hstar_x : star x ≠ 0 := fun h0 ↦ hx0 (by simpa using congrArg star h0)
  have hstar_inv : star lam = lam⁻¹ := by
    have hmul : lam * star lam = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hlam_norm, one_pow,
        Complex.ofReal_one]
    exact (mul_eq_one_iff_inv_eq₀ (fun h0 ↦ by simp [h0] at hlam_norm)).mp hmul |>.symm
  have heig : Module.End.HasEigenvector Φ (lam⁻¹) (star x) := by
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨by rw [hΦ.map_star, hx.apply_eq_smul, star_smul, hstar_inv], hstar_x⟩
  refine ⟨(Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum, ?_⟩
  simp [hlam_norm]

/-- **Cyclic peripheral spectrum**: under hereditary irreducibility, $\sigma(\Phi) \cap \mathbb{T}$
forms a finite cyclic subgroup of $\mathbb{C}^\times$ of order $d \coloneqq |\sigma(\Phi) \cap
\mathbb{T}| \ge 1$ (`CStarAlgebra.peripheralPeriod Φ`), equal to the $d$-th roots of unity
$\{e^{2\pi i j / d} : j \in \mathbb{Z}/d\mathbb{Z}\}$. -/
theorem peripheralSpectrum_eq_range_exp {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) :
    let d := CStarAlgebra.peripheralPeriod Φ
    1 ≤ d ∧ d ≤ Module.finrank ℂ A ∧
      spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 =
        Set.range (fun j : ZMod d ↦
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / d)) := by
  intro d
  obtain ⟨_, hd_pos, hd_le⟩ := hΦ.finite_peripheralSpectrum
  have : NeZero d := ⟨by omega⟩
  have h1_mem : (1 : ℂ) ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
    refine ⟨?_, by simp⟩
    have heig : Module.End.HasEigenvector Φ (1 : ℂ) (1 : A) := by
      rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul]
      exact ⟨hΦ.map_one, one_ne_zero⟩
    exact (Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum
  let H : Subgroup ℂˣ :=
    { carrier := {u : ℂˣ | (u : ℂ) ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1}
      mul_mem' := fun {u v} hu hv ↦ hΦ.peripheralSpectrum_mul_mem hφ hfaith hinv hIrr hu hv
      one_mem' := by simpa using h1_mem
      inv_mem' := fun {u} hu ↦ by
        change ((u⁻¹ : ℂˣ) : ℂ) ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1
        rw [Units.val_inv_eq_inv_val]; exact hΦ.peripheralSpectrum_star_mem hu }
  have hcard_H : Nat.card H = d := by
    have heq : ↥(spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1) ≃ H :=
      { toFun := fun z ↦
          ⟨Units.mk0 z.val (fun h0 ↦ by have hz := z.property.2; simp [h0] at hz), z.property⟩
        invFun := fun u ↦ ⟨(u.val : ℂ), u.property⟩
        left_inv := fun _ ↦ Subtype.ext rfl
        right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }
    rw [← Nat.card_congr heq]; rfl
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have hH_le : H ≤ rootsOfUnity d ℂ := fun u hu ↦ by
    rw [mem_rootsOfUnity, ← hcard_H]
    exact congrArg Subtype.val (pow_card_eq_one' (G := H) (x := ⟨u, hu⟩))
  have hH_eq : H = rootsOfUnity d ℂ :=
    Subgroup.eq_of_le_of_card_ge hH_le (by rw [Complex.card_rootsOfUnity, hcard_H])
  refine ⟨hd_pos, hd_le, ?_⟩
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hz0 : z ≠ 0 := fun h0 ↦ by have h := hz.2; simp [h0] at h
    obtain ⟨i, hi_lt, hi_eq⟩ := (Complex.mem_rootsOfUnity d (Units.mk0 z hz0)).mp
      (by rw [← hH_eq]; exact hz)
    refine ⟨(i : ZMod d), ?_⟩
    change Complex.exp (2 * Real.pi * Complex.I * ((i : ZMod d).val : ℂ) / d) = z
    rw [ZMod.val_natCast_of_lt hi_lt,
      show (2 : ℂ) * Real.pi * Complex.I * (i : ℂ) / d = 2 * Real.pi * Complex.I * ((i : ℂ) / d)
        by ring]
    exact hi_eq
  · rintro ⟨j, rfl⟩
    let u : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / d))
      (Complex.exp_ne_zero _)
    have hu : u ∈ rootsOfUnity d ℂ := by
      rw [Complex.mem_rootsOfUnity]
      refine ⟨j.val, ZMod.val_lt j, ?_⟩
      change Complex.exp _ = Complex.exp _; congr 1; ring
    rw [← hH_eq] at hu; exact hu

end IsSchwarzMap

namespace IsCyclicProjPartition

omit [FiniteDimensional ℂ A] [Nontrivial A] in
/-- For a unital Schwarz map $\Phi$, a partition of unity $(p_i)_{i \in \mathbb{Z}/m\mathbb{Z}}$ of
$*$-projections is $\Phi$-cyclic if and only if $\Phi(p_i) = p_{i-1}$ for all
$i \in \mathbb{Z}/m\mathbb{Z}$. -/
theorem iff_forall_apply_eq {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap) {m : ℕ} [NeZero m]
    {p : ZMod m → A} (hp : CStarAlgebra.IsProjPartitionOfUnity p) :
    Φ.IsCyclicProjPartition p ↔ ∀ i : ZMod m, Φ (p i) = p (i - 1) := by
  refine ⟨fun hcyc j ↦ ?_, fun heq ↦ ⟨hp, fun i x hx ↦ ?_⟩⟩
  · have hmem (i : ZMod m) : p (i - 1) * Φ (p i) * p (i - 1) = Φ (p i) :=
      hcyc.2 i (p i) (by rw [(hp.isStarProjection i).isIdempotentElem.eq,
        (hp.isStarProjection i).isIdempotentElem.eq])
    have hsum1 : ∑ i : ZMod m, Φ (p i) = 1 := by rw [← map_sum, hp.sum_eq_one, hΦ.map_one]
    have hmul_eq : ∀ k : ZMod m, p (k - 1) = Φ (p k) := fun k ↦ by
      have hterm (i : ZMod m) :
          p (k - 1) * Φ (p i) * p (k - 1) = if i = k then Φ (p k) else 0 := by
        split_ifs with hik
        · rw [hik, hmem k]
        · have hne : k - 1 ≠ i - 1 := fun h ↦ hik (sub_left_inj.mp h).symm
          calc p (k - 1) * Φ (p i) * p (k - 1)
              = p (k - 1) * (p (i - 1) * Φ (p i) * p (i - 1)) * p (k - 1) := by rw [hmem i]
            _ = (p (k - 1) * p (i - 1)) * Φ (p i) * (p (i - 1) * p (k - 1)) := by noncomm_ring
            _ = 0 := by rw [hp.mul_eq_zero hne, zero_mul, zero_mul]
      have hLHS : p (k - 1) * (∑ i : ZMod m, Φ (p i)) * p (k - 1) = p (k - 1) := by
        rw [hsum1, mul_one, (hp.isStarProjection (k - 1)).isIdempotentElem.eq]
      have hRHS : p (k - 1) * (∑ i : ZMod m, Φ (p i)) * p (k - 1) = Φ (p k) := by
        rw [Finset.mul_sum, Finset.sum_mul]; simp_rw [hterm]; simp
      exact hLHS.symm.trans hRHS
    exact (hmul_eq j).symm
  · rw [← ((hp.isStarProjection (i - 1)).mem_corner_iff)]
    exact hΦ.apply_mem_corner (hp.isStarProjection i) (hp.isStarProjection (i - 1)) (heq i)
      ((hp.isStarProjection i).mem_corner_iff.mpr hx)

/-- Under hereditary irreducibility, the period $m$ of any $\Phi$-cyclic partition of unity divides
the peripheral period $d = |\sigma(\Phi) \cap \mathbb{T}|$ (and in particular $m \le d$). -/
theorem dvd_peripheralPeriod {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) {m : ℕ} [NeZero m] {p : ZMod m → A}
    (hcyc : Φ.IsCyclicProjPartition p) :
    m ∣ CStarAlgebra.peripheralPeriod Φ ∧ m ≤ CStarAlgebra.peripheralPeriod Φ := by
  have hp := hcyc.1
  have happly : ∀ i : ZMod m, Φ (p i) = p (i - 1) :=
    (iff_forall_apply_eq hΦ hp).mp hcyc
  let η : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hη_prim : IsPrimitiveRoot η m := Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  let w : A := ∑ j : ZMod m, η ^ j.val • p j
  have hw_eig : Φ w = η • w := by
    dsimp [w]; rw [map_sum]
    have hterm : ∀ j : ZMod m, Φ (η ^ j.val • p j) = η • (η ^ (j - 1).val • p (j - 1)) := by
      intro j; rw [map_smul, happly j, smul_smul]; congr 1
      have hpow : η ^ (1 + (j - 1).val) = η ^ j.val := by
        have hj : ((1 + (j - 1).val : ℕ) : ZMod m) = ((j.val : ℕ) : ZMod m) := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp hj) hη_prim.pow_eq_one
      rw [← hpow, pow_add, pow_one]
    simp_rw [hterm, ← Finset.smul_sum]; congr 1
    exact Fintype.sum_equiv (Equiv.subRight (1 : ZMod m)) _ _ fun _ ↦ rfl
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (fun z : A ↦ p 0 * z) h0
    rw [mul_zero, Finset.mul_sum] at hmul
    have hsum0 : ∑ j : ZMod m, p 0 * (η ^ j.val • p j) = p 0 := by
      have hite : ∀ j : ZMod m, p 0 * (η ^ j.val • p j) = if j = 0 then p 0 else 0 := fun j ↦ by
        rw [mul_smul_comm]
        split_ifs with hj
        · rw [hj, ZMod.val_zero, pow_zero, one_smul, (hp.isStarProjection 0).isIdempotentElem.eq]
        · rw [hp.mul_eq_zero (Ne.symm hj), smul_zero]
      simp_rw [hite]; simp
    rw [hsum0] at hmul; exact hp.ne_zero 0 hmul
  have hη_spec : η ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
    refine ⟨?_, ?_⟩
    · have heig : Module.End.HasEigenvector Φ η w := by
        rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]; exact ⟨hw_eig, hw_ne⟩
      exact (Module.End.hasEigenvalue_of_hasEigenvector heig).mem_spectrum
    · simp only [Metric.mem_sphere, dist_zero_right]; exact hη_prim.norm'_eq_one (NeZero.ne m)
  obtain ⟨_, _, hspec_eq⟩ := hΦ.peripheralSpectrum_eq_range_exp hφ hfaith hinv hIrr
  rw [hspec_eq, Set.mem_range] at hη_spec
  obtain ⟨k, hk_eq⟩ := hη_spec
  let d := CStarAlgebra.peripheralPeriod Φ
  have hd_pos : 0 < d := (hΦ.finite_peripheralSpectrum).2.1
  have hη_pow_d : η ^ d = 1 := by
    rw [← hk_eq, ← Complex.exp_natCast_mul]
    have hexp_arg : (d : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / d) =
        ((k.val : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hd_ne]; norm_cast
    rw [hexp_arg, Complex.exp_int_mul_two_pi_mul_I]
  have hdvd : m ∣ d := (hη_prim.pow_eq_one_iff_dvd d).mp hη_pow_d
  exact ⟨hdvd, Nat.le_of_dvd hd_pos hdvd⟩

end IsCyclicProjPartition

namespace IsSchwarzMap

private lemma fourier_coeff_geom_sum {d : ℕ} [NeZero d] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    (j k : ZMod d) (t : ℕ) :
    (∑ r : Fin d, (ζ ^ j.val) ^ r.val * (ζ ^ k.val) ^ ((t + (d - r.val)) % d)) =
      if j = k then (d : ℂ) * (ζ ^ j.val) ^ t else 0 := by
  have hpow_d_k : (ζ ^ k.val) ^ d = 1 := by
    rw [← pow_mul, mul_comm k.val d, pow_mul, hζ.pow_eq_one, one_pow]
  have hmod_k (m : ℕ) : (ζ ^ k.val) ^ (m % d) = (ζ ^ k.val) ^ m := by
    calc (ζ ^ k.val) ^ (m % d) = ((ζ ^ k.val) ^ d) ^ (m / d) * (ζ ^ k.val) ^ (m % d) := by
          rw [hpow_d_k, one_pow, one_mul]
      _ = (ζ ^ k.val) ^ (d * (m / d) + m % d) := by rw [← pow_mul, ← pow_add]
      _ = (ζ ^ k.val) ^ m := by rw [Nat.div_add_mod]
  have hterm (r : Fin d) : (ζ ^ j.val) ^ r.val * (ζ ^ k.val) ^ ((t + (d - r.val)) % d) =
      (ζ ^ k.val) ^ t * (ζ ^ j.val * (ζ ^ k.val)⁻¹) ^ r.val := by
    have hmul_inv : (ζ ^ k.val) ^ (d - r.val) = ((ζ ^ k.val)⁻¹) ^ r.val := by
      have hm : (ζ ^ k.val) ^ (d - r.val) * (ζ ^ k.val) ^ r.val = 1 := by
        rw [← pow_add, Nat.sub_add_cancel r.isLt.le, hpow_d_k]
      rw [inv_pow]
      exact eq_inv_of_mul_eq_one_left hm
    rw [hmod_k, pow_add, hmul_inv, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  split_ifs with hjk
  · subst hjk
    have hne0 : ζ ^ j.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne d))
    simp [mul_inv_cancel₀ hne0, mul_comm]
  · have hne1 : ζ ^ j.val * (ζ ^ k.val)⁻¹ ≠ 1 := fun h1 ↦ by
      have hpow_eq : ζ ^ j.val = ζ ^ k.val := eq_of_mul_inv_eq_one h1
      rcases le_or_gt j.val k.val with hle | hlt
      · have hcancel : ζ ^ (k.val - j.val) = 1 := by
          have hm : ζ ^ j.val * ζ ^ (k.val - j.val) = ζ ^ j.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hle, ← hpow_eq, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne d))) hm
        have hdvd : d ∣ k.val - j.val := (hζ.pow_eq_one_iff_dvd _).mp hcancel
        have hsub0 : k.val - j.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (Nat.sub_lt_of_lt (ZMod.val_lt k))
        exact hjk (ZMod.val_injective d (le_antisymm hle (Nat.le_of_sub_eq_zero hsub0)))
      · have hcancel : ζ ^ (j.val - k.val) = 1 := by
          have hm : ζ ^ k.val * ζ ^ (j.val - k.val) = ζ ^ k.val * 1 := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le, hpow_eq, mul_one]
          exact mul_left_cancel₀ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne d))) hm
        have hdvd : d ∣ j.val - k.val := (hζ.pow_eq_one_iff_dvd _).mp hcancel
        have hsub0 : j.val - k.val = 0 :=
          Nat.eq_zero_of_dvd_of_lt hdvd (Nat.sub_lt_of_lt (ZMod.val_lt j))
        exact hjk (ZMod.val_injective d (le_antisymm (Nat.le_of_sub_eq_zero hsub0) hlt.le))
    have hpow_d : (ζ ^ j.val * (ζ ^ k.val)⁻¹) ^ d = 1 := by
      rw [mul_pow, ← pow_mul, mul_comm j.val d, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
        inv_pow, hpow_d_k, inv_one]
    rw [geom_sum_eq hne1, hpow_d, sub_self, zero_div, mul_zero]

omit [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A] [Nontrivial A] in
private lemma fourierProj_isProjPartitionOfUnity {d : ℕ} [NeZero d] {u : unitary A}
    (hu_pow_d : (u : A) ^ d = 1) {ζ : ℂ} (hζ_prim : IsPrimitiveRoot ζ d) :
    let p : ZMod d → A := fun j ↦
      (d : ℂ)⁻¹ • ∑ r : Fin d, (ζ ^ j.val) ^ r.val • (u : A) ^ r.val
    (∀ j k : ZMod d, p j * p k = if j = k then p j else 0) ∧
      (∀ j : ZMod d, star (p j) = p j) ∧ ∑ j : ZMod d, p j = 1 := by
  intro p
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hu_pow_mod (m : ℕ) : (u : A) ^ m = (u : A) ^ (m % d) := by
    calc (u : A) ^ m = (u : A) ^ (d * (m / d) + m % d) := by rw [Nat.div_add_mod]
      _ = ((u : A) ^ d) ^ (m / d) * (u : A) ^ (m % d) := by rw [pow_add, pow_mul]
      _ = (u : A) ^ (m % d) := by rw [hu_pow_d, one_pow, one_mul]
  have hp_mul (j k : ZMod d) : p j * p k = if j = k then p j else 0 := by
    dsimp only [p]
    rw [smul_mul_smul_comm, Finset.sum_mul]
    have hreidx (r : Fin d) :
        ((ζ ^ j.val) ^ r.val • (u : A) ^ r.val) *
          (∑ s : Fin d, (ζ ^ k.val) ^ s.val • (u : A) ^ s.val) =
        ∑ t : Fin d, ((ζ ^ j.val) ^ r.val *
          (ζ ^ k.val) ^ ((t.val + (d - r.val)) % d)) • (u : A) ^ t.val := by
      rw [Finset.mul_sum]
      let e : Fin d ≃ Fin d :=
        { toFun := fun s ↦ ⟨(r.val + s.val) % d, Nat.mod_lt _ hd_pos⟩
          invFun := fun t ↦ ⟨(t.val + (d - r.val)) % d, Nat.mod_lt _ hd_pos⟩
          left_inv := fun s ↦ Fin.ext (by
            dsimp only
            have hsum : r.val + s.val + (d - r.val) = d + s.val := by
              have hr : r.val ≤ d := r.isLt.le; omega
            rw [Nat.mod_add_mod, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt s.isLt])
          right_inv := fun t ↦ Fin.ext (by
            dsimp only
            have hsum : r.val + (t.val + (d - r.val)) = d + t.val := by
              have hr : r.val ≤ d := r.isLt.le; omega
            rw [Nat.add_mod_mod, hsum, Nat.add_mod_left, Nat.mod_eq_of_lt t.isLt]) }
      refine Fintype.sum_equiv e _ _ fun s ↦ ?_
      have hinv_s : ((e s).val + (d - r.val)) % d = s.val := congrArg Fin.val (e.left_inv s)
      have he_val : (e s).val = (r.val + s.val) % d := rfl
      rw [smul_mul_smul_comm, ← pow_add, hu_pow_mod, ← he_val, hinv_s]
    simp_rw [hreidx]; rw [Finset.sum_comm]
    have hsum_eq : (∑ t : Fin d, ∑ r : Fin d, ((ζ ^ j.val) ^ r.val *
        (ζ ^ k.val) ^ ((t.val + (d - r.val)) % d)) • (u : A) ^ t.val) =
        ∑ t : Fin d, (if j = k then (d : ℂ) * (ζ ^ j.val) ^ t.val else 0) • (u : A) ^ t.val := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_smul, fourier_coeff_geom_sum hζ_prim j k t.val]
    rw [hsum_eq]
    split_ifs with hjk
    · subst hjk; simp_rw [mul_smul, ← Finset.smul_sum, smul_smul]
      rw [← mul_assoc, mul_assoc (d : ℂ)⁻¹, inv_mul_cancel₀ hd_ne, mul_one]
    · simp
  have hp_star (j : ZMod d) : star (p j) = p j := by
    dsimp only [p]
    rw [star_smul, Complex.star_def]
    have hconj_d : (starRingEnd ℂ) (d : ℂ)⁻¹ = (d : ℂ)⁻¹ := by simp
    rw [hconj_d, star_sum]
    have hu_star (r : ℕ) : star ((u : A) ^ r) = (u : A) ^ (d - r % d) := by
      have h1 : (u : A) ^ (r % d) * (u : A) ^ (d - r % d) = 1 := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.mod_lt r hd_pos).le, hu_pow_d]
      have h2 : (u : A) ^ r * (u : A) ^ (d - r % d) = 1 := by rw [hu_pow_mod r, h1]
      have hstar_u : star ((u : A) ^ r) * (u : A) ^ r = 1 := by
        have hmem : (u : A) ^ r ∈ unitary A := (unitary A).pow_mem u.property r
        exact Unitary.star_mul_self_of_mem hmem
      calc star ((u : A) ^ r) = star ((u : A) ^ r) * ((u : A) ^ r * (u : A) ^ (d - r % d)) := by
            rw [h2, mul_one]
        _ = (star ((u : A) ^ r) * (u : A) ^ r) * (u : A) ^ (d - r % d) := by rw [mul_assoc]
        _ = (u : A) ^ (d - r % d) := by rw [hstar_u, one_mul]
    let e : Fin d ≃ Fin d :=
      { toFun := fun r ↦ ⟨(d - r.val) % d, Nat.mod_lt _ hd_pos⟩
        invFun := fun s ↦ ⟨(d - s.val) % d, Nat.mod_lt _ hd_pos⟩
        left_inv := fun r ↦ Fin.ext (by
          dsimp only
          by_cases hr0 : r.val = 0
          · simp [hr0]
          · have hr_lt : r.val < d := r.isLt
            rw [Nat.mod_eq_of_lt (Nat.sub_lt hd_pos (Nat.pos_of_ne_zero hr0)),
              Nat.sub_sub_self hr_lt.le, Nat.mod_eq_of_lt hr_lt])
        right_inv := fun s ↦ Fin.ext (by
          dsimp only
          by_cases hs0 : s.val = 0
          · simp [hs0]
          · have hs_lt : s.val < d := s.isLt
            rw [Nat.mod_eq_of_lt (Nat.sub_lt hd_pos (Nat.pos_of_ne_zero hs0)),
              Nat.sub_sub_self hs_lt.le, Nat.mod_eq_of_lt hs_lt]) }
    have hreidx : ∑ r : Fin d, star ((ζ ^ j.val) ^ r.val • (u : A) ^ r.val) =
        ∑ s : Fin d, (ζ ^ j.val) ^ s.val • (u : A) ^ s.val := by
      refine Fintype.sum_equiv e _ _ fun r ↦ ?_
      rw [star_smul, hu_star r.val, Nat.mod_eq_of_lt r.isLt]
      have he_val : (e r).val = (d - r.val) % d := rfl
      rw [he_val, hu_pow_mod (d - r.val)]
      by_cases hr0 : r.val = 0
      · simp [hr0]
      · rw [Nat.mod_eq_of_lt (Nat.sub_lt hd_pos (Nat.pos_of_ne_zero hr0))]
        congr 1
        have hstar_ζ : star ζ = ζ⁻¹ := by
          have hmul : ζ * star ζ = 1 := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              hζ_prim.norm'_eq_one (NeZero.ne d), one_pow, Complex.ofReal_one]
          exact (mul_eq_one_iff_inv_eq₀ (hζ_prim.ne_zero (NeZero.ne d))).mp hmul |>.symm
        rw [star_pow, star_pow, hstar_ζ]
        have hm : (ζ ^ j.val) ^ r.val * (ζ ^ j.val) ^ (d - r.val) = 1 := by
          rw [← pow_add, Nat.add_sub_cancel' r.isLt.le, ← pow_mul, mul_comm j.val d, pow_mul,
            hζ_prim.pow_eq_one, one_pow]
        rw [inv_pow, inv_pow]
        exact (eq_inv_of_mul_eq_one_right hm).symm
    rw [hreidx]
  have hp_sum : ∑ j : ZMod d, p j = 1 := by
    dsimp only [p]; rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner (r : Fin d) :
        (∑ j : ZMod d, (ζ ^ j.val) ^ r.val • (u : A) ^ r.val) =
          if r = ⟨0, hd_pos⟩ then (d : ℂ) • (1 : A) else 0 := by
      rw [← Finset.sum_smul]
      have hzsum : ∑ j : ZMod d, (ζ ^ j.val) ^ r.val =
          if r = ⟨0, hd_pos⟩ then (d : ℂ) else 0 := by
        have hswap : ∑ j : ZMod d, (ζ ^ j.val) ^ r.val = ∑ j : Fin d, (ζ ^ r.val) ^ j.val := by
          let eqv : Fin d ≃ ZMod d :=
            { toFun := fun i ↦ (i.val : ZMod d)
              invFun := fun z ↦ ⟨z.val, ZMod.val_lt z⟩
              left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
              right_inv := fun z ↦ ZMod.natCast_zmod_val z }
          refine (Fintype.sum_equiv eqv _ _ fun i ↦ ?_).symm
          change (ζ ^ r.val) ^ i.val = (ζ ^ (i.val : ZMod d).val) ^ r.val
          rw [ZMod.val_natCast_of_lt i.isLt, ← pow_mul, ← pow_mul, mul_comm]
        rw [hswap, Fin.sum_univ_eq_sum_range]
        split_ifs with hr0
        · subst hr0; simp
        · have hr_val : r.val ≠ 0 := fun h ↦ hr0 (Fin.ext h)
          have hne1 : ζ ^ r.val ≠ 1 := fun h1 ↦
            hr_val (Nat.eq_zero_of_dvd_of_lt ((hζ_prim.pow_eq_one_iff_dvd r.val).mp h1) r.isLt)
          rw [geom_sum_eq hne1, ← pow_mul, mul_comm r.val d, pow_mul, hζ_prim.pow_eq_one, one_pow,
            sub_self, zero_div]
      rw [hzsum]; split_ifs with hr0
      · subst hr0; simp
      · simp
    simp_rw [hinner]; rw [Finset.sum_ite_eq']
    simp [Finset.mem_univ, smul_smul, inv_mul_cancel₀ hd_ne]
  exact ⟨hp_mul, hp_star, hp_sum⟩

/-- **Fagnola--Pellicer cyclic partition theorem**: under hereditary irreducibility, with
$d = |\sigma(\Phi) \cap \mathbb{T}| \ge 1$ (`CStarAlgebra.peripheralPeriod Φ`), there exists a
unitary $u \in \mathcal{U}(A)$ satisfying $\Phi(u) = e^{-2\pi i / d} u$ and $u^d = 1$, and its
spectral Fourier projections
$p_j = \frac{1}{d} \sum_{r=0}^{d-1} e^{2\pi i j r / d} u^r$ ($j \in \mathbb{Z}/d\mathbb{Z}$)
form a $\Phi$-cyclic partition of unity of maximal size $d$. -/
theorem exists_unitary_pow_eq_one_cyclicProjPartition {Φ : A →ₗ[ℂ] A} (hΦ : Φ.IsSchwarzMap)
    (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful) (hinv : ∀ x : A, φ (Φ x) = φ x)
    (hIrr : Φ.IsHereditarilyIrreducible) :
    let d := CStarAlgebra.peripheralPeriod Φ
    ∃ (_ : NeZero d) (u : unitary A),
      Φ (u : A) = Complex.exp (-2 * Real.pi * Complex.I / d) • (u : A) ∧ (u : A) ^ d = 1 ∧
      let p : ZMod d → A := fun j ↦
        (d : ℂ)⁻¹ • ∑ r : Fin d,
          Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / d) •
            (u : A) ^ r.val
      Φ.IsCyclicProjPartition p := by
  intro d
  obtain ⟨hd_pos, _, hspec_eq⟩ := hΦ.peripheralSpectrum_eq_range_exp hφ hfaith hinv hIrr
  have hd : NeZero d := ⟨by omega⟩
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ_prim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d (NeZero.ne d)
  have hζ_inv_spec : ζ⁻¹ ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
    have hζ_mem : ζ ∈ spectrum ℂ Φ ∩ Metric.sphere (0 : ℂ) 1 := by
      rw [hspec_eq, Set.mem_range]
      by_cases hd1 : d = 1
      · refine ⟨0, ?_⟩
        change Complex.exp (2 * Real.pi * Complex.I * ((0 : ZMod d).val : ℂ) / d) = ζ
        rw [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero]
        dsimp [ζ]; rw [hd1, Nat.cast_one, div_one, Complex.exp_two_pi_mul_I]
      · refine ⟨(1 : ZMod d), ?_⟩
        change Complex.exp (2 * Real.pi * Complex.I * ((1 : ZMod d).val : ℂ) / d) = ζ
        rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]; simp [ζ]
    exact hΦ.peripheralSpectrum_star_mem hζ_mem
  have hζ_inv_eq : ζ⁻¹ = Complex.exp (-2 * Real.pi * Complex.I / d) := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hζ_inv_norm : ‖ζ⁻¹‖ = 1 := by simpa using hζ_inv_spec.2
  obtain ⟨v, hv_eig⟩ := hΦ.exists_unitary_eigenvector_of_mem_spectrum hφ hfaith hinv hIrr
    hζ_inv_spec.1 hζ_inv_norm
  have hv_pow (r : ℕ) : Φ ((v : A) ^ r) = (ζ⁻¹) ^ r • (v : A) ^ r := by
    induction r with
    | zero => simpa using hΦ.map_one
    | succ r ih =>
        rw [pow_succ', hΦ.map_mul_right_of_apply_eq_smul hfaith hinv hζ_inv_norm hv_eig, ih,
          mul_smul_comm, smul_smul, pow_succ']
  have hvd_fix : Φ ((v : A) ^ d) = (v : A) ^ d := by
    rw [hv_pow d, inv_pow, hζ_prim.pow_eq_one, inv_one, one_smul]
  have hvd_ker : (v : A) ^ d ∈ LinearMap.ker (Φ - LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hvd_fix, sub_self]
  rw [(hΦ.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap hfaith hinv).mp hIrr,
    LinearMap.mem_range] at hvd_ker
  rcases hvd_ker with ⟨α, hα⟩
  rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one] at hα
  have hα_norm : ‖α‖ = 1 := by
    have hvn : ‖(v : A) ^ d‖ = 1 := by
      have hvd_unit : ((v ^ d : unitary A) : A) = (v : A) ^ d := rfl
      rw [← hvd_unit]; exact CStarRing.norm_coe_unitary (v ^ d)
    rw [← hα, norm_smul, norm_one, mul_one] at hvn; exact hvn
  let β : ℂ := Complex.exp ((Complex.arg α / d : ℝ) * Complex.I)
  have hβ_norm : ‖β‖ = 1 := Complex.norm_exp_ofReal_mul_I (Complex.arg α / d)
  have hβ_pow : β ^ d = α := by
    dsimp [β]; rw [← Complex.exp_natCast_mul]
    have hmul : (d : ℂ) * ((Complex.arg α / d : ℝ) * Complex.I) = Complex.arg α * Complex.I := by
      push_cast; field_simp [hd_ne]
    rw [hmul]; simpa [hα_norm] using Complex.norm_mul_exp_arg_mul_I α
  have hβ_mul_star : β * star β = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ_norm, one_pow,
      Complex.ofReal_one]
  have hstar_mul_β : star β * β = 1 := by rw [mul_comm, hβ_mul_star]
  let u_val : A := star β • (v : A)
  have hu_mem : u_val ∈ unitary A := by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · rw [star_smul, star_star, smul_mul_smul_comm, Unitary.coe_star_mul_self v, hβ_mul_star,
        one_smul]
    · have hvs : (v : A) * star (v : A) = 1 := Unitary.mul_star_self_of_mem v.property
      rw [star_smul, star_star, smul_mul_smul_comm, hvs, hstar_mul_β, one_smul]
  let u : unitary A := ⟨u_val, hu_mem⟩
  have hu_eig_zeta : Φ (u : A) = ζ⁻¹ • (u : A) := by
    change Φ (star β • (v : A)) = _; rw [map_smul, hv_eig, smul_comm]
  have hu_eig : Φ (u : A) = Complex.exp (-2 * Real.pi * Complex.I / d) • (u : A) := by
    rw [hu_eig_zeta, hζ_inv_eq]
  have hu_pow_d : (u : A) ^ d = 1 := by
    change (star β • (v : A)) ^ d = 1
    rw [smul_pow, ← hα, smul_smul, ← hβ_pow, ← mul_pow, hstar_mul_β, one_pow, one_smul]
  have hu_pow (r : ℕ) : Φ ((u : A) ^ r) = (ζ⁻¹) ^ r • (u : A) ^ r := by
    induction r with
    | zero => simpa using hΦ.map_one
    | succ r ih =>
        rw [pow_succ', hΦ.map_mul_right_of_apply_eq_smul hfaith hinv hζ_inv_norm hu_eig_zeta, ih,
          mul_smul_comm, smul_smul, pow_succ']
  have hexp_pow (j : ZMod d) (r : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (r : ℂ) / d) = (ζ ^ j.val) ^ r := by
    dsimp [ζ]; rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]; congr 1; ring
  let p : ZMod d → A := fun j ↦
    (d : ℂ)⁻¹ • ∑ r : Fin d,
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) * (r.val : ℂ) / d) • (u : A) ^ r.val
  let p' : ZMod d → A := fun j ↦
    (d : ℂ)⁻¹ • ∑ r : Fin d, (ζ ^ j.val) ^ r.val • (u : A) ^ r.val
  have hp_eq : p = p' := by
    ext j; dsimp [p, p']; congr 2; ext r; rw [hexp_pow]
  obtain ⟨hp_mul', hp_star', hp_sum'⟩ := fourierProj_isProjPartitionOfUnity hu_pow_d hζ_prim
  have hp_mul (j k : ZMod d) : p j * p k = if j = k then p j else 0 := by
    rw [hp_eq]; exact hp_mul' j k
  have hp_star (j : ZMod d) : star (p j) = p j := by
    rw [hp_eq]; exact hp_star' j
  have hp_sum : ∑ j : ZMod d, p j = 1 := by
    rw [hp_eq]; exact hp_sum'
  have hp_apply (j : ZMod d) : Φ (p j) = p (j - 1) := by
    rw [hp_eq]; dsimp [p']; rw [map_smul, map_sum]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, hu_pow r.val, smul_smul]; congr 1
    rw [← mul_pow]; congr 1
    have h1 : (j.val : ℕ) ≡ 1 + (j - 1).val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    have hpow_eq : ζ ^ j.val = ζ ^ (1 + (j - 1).val) :=
      pow_eq_pow_of_modEq h1 hζ_prim.pow_eq_one
    have hne : ζ ≠ 0 := hζ_prim.ne_zero (NeZero.ne d)
    rw [hpow_eq, pow_add, pow_one, mul_comm ζ, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hp_ne (j : ZMod d) : p j ≠ 0 := fun h0 ↦ by
    have hall : ∀ k : ZMod d, p k = 0 := fun k ↦ by
      obtain ⟨m, hm⟩ : ∃ m : ℕ, j - (m : ZMod d) = k :=
        ⟨(j - k).val, by rw [ZMod.natCast_zmod_val, sub_sub_cancel]⟩
      rw [← hm]; clear hm
      induction m with
      | zero => simpa using h0
      | succ m ih =>
          rw [show j - ((m + 1 : ℕ) : ZMod d) = (j - (m : ZMod d)) - 1 by push_cast; ring,
            ← hp_apply, ih, map_zero]
    have hsum0 : ∑ k : ZMod d, p k = 0 := Finset.sum_eq_zero fun k _ ↦ hall k
    rw [hp_sum] at hsum0; exact one_ne_zero hsum0
  have hpart : CStarAlgebra.IsProjPartitionOfUnity p := by
    refine ⟨fun j ↦ ⟨?_, hp_star j⟩, hp_ne, fun j k hjk ↦ ?_, hp_sum⟩
    · change p j * p j = p j; simpa using hp_mul j j
    · change p j * p k = 0; simpa [hjk] using hp_mul j k
  exact ⟨hd, u, hu_eig, hu_pow_d,
    (LinearMap.IsCyclicProjPartition.iff_forall_apply_eq hΦ hpart).mpr hp_apply⟩

/-- When $2 \le d = |\sigma(\Phi) \cap \mathbb{T}|$ (equivalently, $\Phi$ is hereditarily
irreducible and non-ergodic), there exists a $\Phi$-cyclic partition of unity of period $d \ge 2$.
-/
theorem exists_cyclicProjPartition_of_two_le_peripheralPeriod {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful)
    (hinv : ∀ x : A, φ (Φ x) = φ x) (hIrr : Φ.IsHereditarilyIrreducible)
    (hd2 : 2 ≤ CStarAlgebra.peripheralPeriod Φ) :
    ∃ (d : ℕ) (_ : NeZero d), 2 ≤ d ∧ ∃ p : ZMod d → A, Φ.IsCyclicProjPartition p := by
  obtain ⟨hd, u, _, _, hcyc⟩ :=
    hΦ.exists_unitary_pow_eq_one_cyclicProjPartition hφ hfaith hinv hIrr
  exact ⟨CStarAlgebra.peripheralPeriod Φ, hd, hd2, _, hcyc⟩

/-- **Ergodic Dichotomy for Unital Schwarz Maps**: for a faithful-state-preserving unital Schwarz
map $\Phi$ on a nontrivial finite-dimensional $C^*$-algebra, $\Phi^k(x) \to \varphi(x) 1$ for all
$x \in A$ if and only if $\Phi$ is hereditarily irreducible and admits no $\Phi$-cyclic partition
of unity of period $d \ge 2$. -/
theorem forall_tendsto_pow_iff_isHereditarilyIrreducible_and_not_exists_cyc {Φ : A →ₗ[ℂ] A}
    (hΦ : Φ.IsSchwarzMap) (hφ : φ ∈ TauCeti.stateSpace A) (hfaith : φ.IsFaithful)
    (hinv : ∀ x : A, φ (Φ x) = φ x) :
    (∀ x : A, Tendsto (fun k : ℕ ↦ (Φ ^ k) x) atTop (𝓝 (φ x • 1))) ↔
      Φ.IsHereditarilyIrreducible ∧
        ¬ ∃ (d : ℕ) (_ : NeZero d), 2 ≤ d ∧ ∃ p : ZMod d → A, Φ.IsCyclicProjPartition p := by
  have hspan_range : Submodule.span ℂ {(1 : A)} = LinearMap.range (Algebra.linearMap ℂ A) := by
    ext x
    rw [Submodule.mem_span_singleton, LinearMap.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, hc]
    · rw [← hc, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  rw [hΦ.forall_tendsto_pow_iff_peripheral_spectrum_eq_one hφ hfaith hinv, hspan_range,
    ← hΦ.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap hfaith hinv]
  refine ⟨fun ⟨hspec, hIrr⟩ ↦ ⟨hIrr, ?_⟩, fun ⟨hIrr, hnocyc⟩ ↦ ⟨?_, hIrr⟩⟩
  · rintro ⟨m, hm, hm2, p, hcyc⟩
    obtain ⟨_, hle⟩ := hcyc.dvd_peripheralPeriod hΦ hφ hfaith hinv hIrr
    have hd1 : CStarAlgebra.peripheralPeriod Φ = 1 := by
      rw [CStarAlgebra.peripheralPeriod_def, hspec]; simp
    omega
  · obtain ⟨hd_pos, _, hspec_eq⟩ := hΦ.peripheralSpectrum_eq_range_exp hφ hfaith hinv hIrr
    have : NeZero (CStarAlgebra.peripheralPeriod Φ) := ⟨by omega⟩
    have hd1 : CStarAlgebra.peripheralPeriod Φ = 1 := by
      by_contra hne
      exact hnocyc (hΦ.exists_cyclicProjPartition_of_two_le_peripheralPeriod
        hφ hfaith hinv hIrr (by omega))
    rw [hspec_eq]
    ext z
    simp only [Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hz ↦ ⟨0, by rw [ZMod.val_zero, hd1]; simp [hz]⟩⟩
    rintro ⟨j, rfl⟩
    have hj0 : j.val = 0 := by have := ZMod.val_lt j; omega
    simp [hj0]

end IsSchwarzMap

end CyclicPeripheral

end LinearMap

/-! ### Concrete non-abelian witness on $\mathcal{B}(\mathbb{C}^2)$ -/

namespace CStarAlgebra

section SwapDecoherenceWitness

local notation "e₂" => EuclideanSpace.basisFun (Fin 2) ℂ
local notation "M₂" => EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

private lemma rankOne_mul_finTwo (i j k l : Fin 2) :
    InnerProductSpace.rankOne ℂ (e₂ i) (e₂ j) * InnerProductSpace.rankOne ℂ (e₂ k) (e₂ l) =
      if j = k then InnerProductSpace.rankOne ℂ (e₂ i) (e₂ l) else 0 := by
  change InnerProductSpace.rankOne ℂ _ _ ∘L InnerProductSpace.rankOne ℂ _ _ = _
  rw [InnerProductSpace.rankOne_comp_rankOne, (e₂).inner_eq_ite]; split_ifs <;> simp

private lemma rankOne_zero_add_one_finTwo :
    InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) + InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) = 1 := by
  apply ContinuousLinearMap.coe_injective; apply (e₂).toBasis.ext; intro i
  change ((InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
    InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)) ((e₂).toBasis i)) =
    (1 : M₂) ((e₂).toBasis i)
  rw [add_apply, one_apply_eq_self, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, (e₂).coe_toBasis, (e₂).inner_eq_ite, (e₂).inner_eq_ite]
  fin_cases i <;> simp

/-- Swap-decoherence unital Schwarz channel on the non-abelian $C^*$-algebra
$\mathcal{B}(\mathbb{C}^2)$:
$\Phi(T) = \langle e_1, T e_1 \rangle P_0 + \langle e_0, T e_0 \rangle P_1$, where
$P_i = |e_i\rangle\langle e_i|$. -/
noncomputable def swapDecoherenceChannel : M₂ →ₗ[ℂ] M₂ where
  toFun T :=
    ⟪e₂ 1, T (e₂ 1)⟫_ℂ • InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
      ⟪e₂ 0, T (e₂ 0)⟫_ℂ • InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)
  map_add' S T := by
    simp only [add_apply, inner_add_right, add_smul]
    abel
  map_smul' c T := by
    simp only [smul_apply, inner_smul_right, RingHom.id_apply, smul_add, smul_smul]

theorem swapDecoherenceChannel_def (T : M₂) :
    swapDecoherenceChannel T =
      ⟪e₂ 1, T (e₂ 1)⟫_ℂ • InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
        ⟪e₂ 0, T (e₂ 0)⟫_ℂ • InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) := rfl

@[simp, grind =]
theorem swapDecoherenceChannel_apply (T : M₂) :
    swapDecoherenceChannel T =
      ⟪e₂ 1, T (e₂ 1)⟫_ℂ • InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
        ⟪e₂ 0, T (e₂ 0)⟫_ℂ • InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) := rfl

/-- `swapDecoherenceChannel` is a unital Schwarz map on $\mathcal{B}(\mathbb{C}^2)$. -/
theorem isSchwarzMap_swapDecoherenceChannel : swapDecoherenceChannel.IsSchwarzMap := by
  let P₀ := InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0)
  let P₁ := InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)
  have hP₀ : IsStarProjection P₀ :=
    InnerProductSpace.isStarProjection_rankOne_self ((e₂).orthonormal.1 0)
  have hP₁ : IsStarProjection P₁ :=
    InnerProductSpace.isStarProjection_rankOne_self ((e₂).orthonormal.1 1)
  have hP₀₁ : P₀ * P₁ = 0 := by rw [rankOne_mul_finTwo]; simp
  have hP₁₀ : P₁ * P₀ = 0 := by rw [rankOne_mul_finTwo]; simp
  refine ⟨?_, fun T hT ↦ ?_, fun T ↦ ?_⟩
  · rw [swapDecoherenceChannel_apply]
    simp only [one_apply_eq_self, (e₂).inner_eq_ite, ↓reduceIte, one_smul]
    exact rankOne_zero_add_one_finTwo
  · rw [swapDecoherenceChannel_apply]
    have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
    have h0 : 0 ≤ ⟪e₂ 0, T (e₂ 0)⟫_ℂ := hpos.inner_nonneg_right _
    have h1 : 0 ≤ ⟪e₂ 1, T (e₂ 1)⟫_ℂ := hpos.inner_nonneg_right _
    have hc0 : 0 ≤ (⟪e₂ 0, T (e₂ 0)⟫_ℂ).re := (Complex.nonneg_iff.mp h0).1
    have hc1 : 0 ≤ (⟪e₂ 1, T (e₂ 1)⟫_ℂ).re := (Complex.nonneg_iff.mp h1).1
    have heq0 : ⟪e₂ 0, T (e₂ 0)⟫_ℂ = ((⟪e₂ 0, T (e₂ 0)⟫_ℂ).re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp h0).2.symm
    have heq1 : ⟪e₂ 1, T (e₂ 1)⟫_ℂ = ((⟪e₂ 1, T (e₂ 1)⟫_ℂ).re : ℂ) :=
      Complex.ext rfl (Complex.nonneg_iff.mp h1).2.symm
    rw [heq0, heq1, Complex.coe_smul, Complex.coe_smul]
    exact add_nonneg (smul_nonneg hc1 hP₀.nonneg) (smul_nonneg hc0 hP₁.nonneg)
  · have hcs (i : Fin 2) :
        star ⟪e₂ i, T (e₂ i)⟫_ℂ * ⟪e₂ i, T (e₂ i)⟫_ℂ ≤ ⟪e₂ i, (star T * T) (e₂ i)⟫_ℂ := by
      have h1 : ‖e₂ i‖ = 1 := (e₂).orthonormal.1 i
      have hinner : ⟪e₂ i, (star T * T) (e₂ i)⟫_ℂ = ((‖T (e₂ i)‖ ^ 2 : ℝ) : ℂ) := by
        change ⟪e₂ i, (ContinuousLinearMap.adjoint (𝕜 := ℂ) T ∘L T) (e₂ i)⟫_ℂ = _
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
          inner_self_eq_norm_sq_to_K]; norm_cast
      have hmul : star ⟪e₂ i, T (e₂ i)⟫_ℂ * ⟪e₂ i, T (e₂ i)⟫_ℂ =
          ((‖⟪e₂ i, T (e₂ i)⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, hinner, ← sub_nonneg, ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
      have hle := norm_inner_le_norm (𝕜 := ℂ) (e₂ i) (T (e₂ i))
      rw [h1, one_mul] at hle
      exact sq_le_sq' (by linarith [norm_nonneg (⟪e₂ i, T (e₂ i)⟫_ℂ), norm_nonneg (T (e₂ i))]) hle
    have hLHS : star (swapDecoherenceChannel T) * swapDecoherenceChannel T =
        (star ⟪e₂ 1, T (e₂ 1)⟫_ℂ * ⟪e₂ 1, T (e₂ 1)⟫_ℂ) • P₀ +
          (star ⟪e₂ 0, T (e₂ 0)⟫_ℂ * ⟪e₂ 0, T (e₂ 0)⟫_ℂ) • P₁ := by
      change star (⟪e₂ 1, T (e₂ 1)⟫_ℂ • P₀ + ⟪e₂ 0, T (e₂ 0)⟫_ℂ • P₁) *
        (⟪e₂ 1, T (e₂ 1)⟫_ℂ • P₀ + ⟪e₂ 0, T (e₂ 0)⟫_ℂ • P₁) = _
      rw [StarAddMonoid.star_add, star_smul, star_smul, hP₀.isSelfAdjoint.star_eq,
        hP₁.isSelfAdjoint.star_eq, add_mul, mul_add, mul_add, smul_mul_smul_comm,
        smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, hP₀.isIdempotentElem.eq,
        hP₁.isIdempotentElem.eq, hP₀₁, hP₁₀, smul_zero, smul_zero, add_zero, zero_add]
    have hdiff : swapDecoherenceChannel (star T * T) -
        star (swapDecoherenceChannel T) * swapDecoherenceChannel T =
        (⟪e₂ 1, (star T * T) (e₂ 1)⟫_ℂ - star ⟪e₂ 1, T (e₂ 1)⟫_ℂ * ⟪e₂ 1, T (e₂ 1)⟫_ℂ) • P₀ +
          (⟪e₂ 0, (star T * T) (e₂ 0)⟫_ℂ - star ⟪e₂ 0, T (e₂ 0)⟫_ℂ * ⟪e₂ 0, T (e₂ 0)⟫_ℂ) • P₁ := by
      rw [hLHS]; change (⟪e₂ 1, (star T * T) (e₂ 1)⟫_ℂ • P₀ + ⟪e₂ 0, (star T * T) (e₂ 0)⟫_ℂ • P₁) -
        _ = _; module
    rw [← sub_nonneg, hdiff]
    let d₀ : ℂ := ⟪e₂ 0, (star T * T) (e₂ 0)⟫_ℂ - star ⟪e₂ 0, T (e₂ 0)⟫_ℂ * ⟪e₂ 0, T (e₂ 0)⟫_ℂ
    let d₁ : ℂ := ⟪e₂ 1, (star T * T) (e₂ 1)⟫_ℂ - star ⟪e₂ 1, T (e₂ 1)⟫_ℂ * ⟪e₂ 1, T (e₂ 1)⟫_ℂ
    have h0' : 0 ≤ d₀ := sub_nonneg.mpr (hcs 0)
    have h1' : 0 ≤ d₁ := sub_nonneg.mpr (hcs 1)
    have hr0 : d₀ = ((d₀.re : ℝ) : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp h0').2.symm
    have hr1 : d₁ = ((d₁.re : ℝ) : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp h1').2.symm
    change 0 ≤ d₁ • P₀ + d₀ • P₁
    rw [hr0, hr1, Complex.coe_smul, Complex.coe_smul]
    exact add_nonneg (smul_nonneg (Complex.nonneg_iff.mp h1').1 hP₀.nonneg)
      (smul_nonneg (Complex.nonneg_iff.mp h0').1 hP₁.nonneg)

/-- `swapDecoherenceChannel` preserves `normalizedTraceFinTwo`. -/
theorem normalizedTraceFinTwo_swapDecoherenceChannel (T : M₂) :
    normalizedTraceFinTwo (swapDecoherenceChannel T) = normalizedTraceFinTwo T := by
  rw [normalizedTraceFinTwo_def, swapDecoherenceChannel_apply, normalizedTraceFinTwo_def]
  simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite,
    inner_add_right, inner_smul_right]
  simp; ring

/-- `swapDecoherenceChannel` is hereditarily irreducible on $\mathcal{B}(\mathbb{C}^2)$. -/
theorem isHereditarilyIrreducible_swapDecoherenceChannel :
    swapDecoherenceChannel.IsHereditarilyIrreducible := by
  have hiff :=
    isSchwarzMap_swapDecoherenceChannel.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap
      normalizedTraceFinTwo_faithful normalizedTraceFinTwo_swapDecoherenceChannel
  rw [hiff]
  ext T
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, LinearMap.mem_range]
  refine ⟨fun hT ↦ ⟨⟪e₂ 0, T (e₂ 0)⟫_ℂ, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h01 : ⟪e₂ 1, T (e₂ 1)⟫_ℂ = ⟪e₂ 0, T (e₂ 0)⟫_ℂ := by
      have hev := congrArg (fun S : M₂ ↦ ⟪e₂ 0, S (e₂ 0)⟫_ℂ) hT
      simp only [swapDecoherenceChannel_apply, add_apply, smul_apply,
        InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, inner_add_right,
        inner_smul_right] at hev
      simpa using hev
    rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
    calc ⟪e₂ 0, T (e₂ 0)⟫_ℂ • (1 : M₂)
        = ⟪e₂ 0, T (e₂ 0)⟫_ℂ •
            (InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) +
              InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)) := by rw [rankOne_zero_add_one_finTwo]
      _ = swapDecoherenceChannel T := by rw [swapDecoherenceChannel_apply, h01, smul_add]
      _ = T := hT
  · rw [← hc, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, swapDecoherenceChannel_apply]
    simp only [smul_apply, one_apply_eq_self, inner_smul_right, (e₂).inner_eq_ite, ↓reduceIte,
      mul_one, ← smul_add, rankOne_zero_add_one_finTwo]

/-- The cyclic projection partition $(P_0, P_1)$ of period $2$ for `swapDecoherenceChannel`. -/
noncomputable def swapDecoherencePartition : ZMod 2 → M₂
  | ⟨0, _⟩ => InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0)
  | ⟨1, _⟩ => InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)

/-- `(P₀, P₁)` is a $\Phi$-cyclic partition of unity of period $2$ for `swapDecoherenceChannel`. -/
theorem isCyclicProjPartition_swapDecoherenceChannel :
    swapDecoherenceChannel.IsCyclicProjPartition swapDecoherencePartition := by
  have hpart : IsProjPartitionOfUnity swapDecoherencePartition := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
    · fin_cases i
      · exact InnerProductSpace.isStarProjection_rankOne_self ((e₂).orthonormal.1 0)
      · exact InnerProductSpace.isStarProjection_rankOne_self ((e₂).orthonormal.1 1)
    · fin_cases i
      · exact InnerProductSpace.rankOne_ne_zero
          ((e₂).orthonormal.ne_zero 0) ((e₂).orthonormal.ne_zero 0)
      · exact InnerProductSpace.rankOne_ne_zero
          ((e₂).orthonormal.ne_zero 1) ((e₂).orthonormal.ne_zero 1)
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) *
            InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) = 0; rw [rankOne_mul_finTwo]; simp
      · change InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1) *
            InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0) = 0; rw [rankOne_mul_finTwo]; simp
      · exact absurd rfl hij
    · have hsum : ∑ i : ZMod 2, swapDecoherencePartition i =
          swapDecoherencePartition 0 + swapDecoherencePartition 1 := by
        change ∑ i : Fin 2, swapDecoherencePartition i = _
        exact Fin.sum_univ_two _
      rw [hsum]
      exact rankOne_zero_add_one_finTwo
  rw [LinearMap.IsCyclicProjPartition.iff_forall_apply_eq isSchwarzMap_swapDecoherenceChannel hpart]
  intro i
  fin_cases i
  · change swapDecoherenceChannel (InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0)) =
        InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)
    rw [swapDecoherenceChannel_apply]
    simp only [InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, inner_smul_right]; simp
  · change swapDecoherenceChannel (InnerProductSpace.rankOne ℂ (e₂ 1) (e₂ 1)) =
        InnerProductSpace.rankOne ℂ (e₂ 0) (e₂ 0)
    rw [swapDecoherenceChannel_apply]
    simp only [InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, inner_smul_right]; simp

/-- `swapDecoherenceChannel` has peripheral period $2$, is hereditarily irreducible, and is
non-ergodic on $\mathcal{B}(\mathbb{C}^2)$. -/
theorem peripheralPeriod_swapDecoherenceChannel :
    peripheralPeriod swapDecoherenceChannel = 2 ∧
      ¬ ∀ T : M₂, Tendsto (fun k : ℕ ↦ (swapDecoherenceChannel ^ k) T) atTop
        (𝓝 (normalizedTraceFinTwo T • 1)) := by
  have hnot : ¬ ∀ T : M₂, Tendsto (fun k : ℕ ↦ (swapDecoherenceChannel ^ k) T) atTop
      (𝓝 (normalizedTraceFinTwo T • 1)) := fun h ↦ by
    have hiff :=
      LinearMap.IsSchwarzMap.forall_tendsto_pow_iff_isHereditarilyIrreducible_and_not_exists_cyc
        isSchwarzMap_swapDecoherenceChannel normalizedTraceFinTwo_mem_stateSpace
        normalizedTraceFinTwo_faithful normalizedTraceFinTwo_swapDecoherenceChannel
    exact (hiff.mp h).2
      ⟨2, inferInstance, le_rfl, swapDecoherencePartition,
        isCyclicProjPartition_swapDecoherenceChannel⟩
  have hdvd : 2 ∣ peripheralPeriod swapDecoherenceChannel :=
    isCyclicProjPartition_swapDecoherenceChannel.dvd_peripheralPeriod
      isSchwarzMap_swapDecoherenceChannel normalizedTraceFinTwo_mem_stateSpace
      normalizedTraceFinTwo_faithful normalizedTraceFinTwo_swapDecoherenceChannel
      isHereditarilyIrreducible_swapDecoherenceChannel |>.1
  have hle : peripheralPeriod swapDecoherenceChannel ≤ 2 := by
    have hsub : spectrum ℂ swapDecoherenceChannel ∩ Metric.sphere (0 : ℂ) 1 ⊆ {1, -1} := by
      intro μ hμ
      obtain ⟨T, hT⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ.1).exists_hasEigenvector
      have hT_ne : T ≠ 0 := (Module.End.hasEigenvector_iff.mp hT).2
      have hT_eq : swapDecoherenceChannel T = μ • T := hT.apply_eq_smul
      by_cases hμ1 : μ = 1
      · simp [hμ1]
      · by_cases hμm1 : μ = -1
        · simp [hμm1]
        · exfalso
          have hev0 := congrArg (fun S : M₂ ↦ ⟪e₂ 0, S (e₂ 0)⟫_ℂ) hT_eq
          have hev1 := congrArg (fun S : M₂ ↦ ⟪e₂ 1, S (e₂ 1)⟫_ℂ) hT_eq
          simp only [swapDecoherenceChannel_apply, add_apply, smul_apply,
            InnerProductSpace.rankOne_apply, (e₂).inner_eq_ite, inner_add_right,
            inner_smul_right] at hev0 hev1
          have h0_eq : ⟪e₂ 1, T (e₂ 1)⟫_ℂ = μ * ⟪e₂ 0, T (e₂ 0)⟫_ℂ := by simpa using hev0
          have h1_eq : ⟪e₂ 0, T (e₂ 0)⟫_ℂ = μ * ⟪e₂ 1, T (e₂ 1)⟫_ℂ := by simpa using hev1
          have h0 : (μ ^ 2 - 1) * ⟪e₂ 0, T (e₂ 0)⟫_ℂ = 0 := by
            linear_combination -h1_eq - μ * h0_eq
          have hfac : μ ^ 2 - 1 ≠ 0 := fun hf ↦
            (sq_eq_one_iff.mp (sub_eq_zero.mp hf)).elim hμ1 hμm1
          have hc0 : ⟪e₂ 0, T (e₂ 0)⟫_ℂ = 0 := (mul_eq_zero.mp h0).resolve_left hfac
          have hc1 : ⟪e₂ 1, T (e₂ 1)⟫_ℂ = 0 := by rw [hc0, mul_zero] at h0_eq; exact h0_eq
          have hST0 : swapDecoherenceChannel T = 0 := by
            rw [swapDecoherenceChannel_apply, hc0, hc1, zero_smul, zero_smul, add_zero]
          rw [hST0] at hT_eq
          have hμ0 : μ = 0 := by
            by_contra hnz; exact hT_ne (smul_eq_zero.mp hT_eq.symm |>.resolve_left hnz)
          have hn := hμ.2; simp [hμ0] at hn
    let s : Finset ℂ := {1, -1}
    have hsub_fin : spectrum ℂ swapDecoherenceChannel ∩ Metric.sphere (0 : ℂ) 1 ⊆ (s : Set ℂ) := by
      simpa [s] using hsub
    have hcard : Nat.card ↥(spectrum ℂ swapDecoherenceChannel ∩ Metric.sphere (0 : ℂ) 1) ≤
        Nat.card ↥(s : Set ℂ) :=
      Nat.card_le_card_of_injective (Set.inclusion hsub_fin) (Set.inclusion_injective hsub_fin)
    have hcard2 : Nat.card ↥(s : Set ℂ) ≤ 2 := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      exact (Finset.card_insert_le 1 {-1}).trans (by simp)
    exact hcard.trans hcard2
  have hd_pos : 0 < peripheralPeriod swapDecoherenceChannel :=
    isSchwarzMap_swapDecoherenceChannel.finite_peripheralSpectrum.2.1
  exact ⟨Nat.le_antisymm hle (Nat.le_of_dvd hd_pos hdvd), hnot⟩

/-- `strictDepolarizingChannel` has peripheral period $1$, is hereditarily irreducible, and is
ergodic on $\mathcal{B}(\mathbb{C}^2)$. -/
theorem peripheralPeriod_strictDepolarizingChannel :
    peripheralPeriod strictDepolarizingChannel = 1 ∧
      strictDepolarizingChannel.IsHereditarilyIrreducible := by
  have h1 : peripheralPeriod strictDepolarizingChannel = 1 := by
    rw [peripheralPeriod_def, peripheralSpectrum_strictDepolarizingChannel]; simp
  have hirr : strictDepolarizingChannel.IsHereditarilyIrreducible := by
    have hiff := LinearMap.IsSchwarzMap.isHereditarilyIrreducible_iff_ker_sub_id_eq_range_algebraMap
      isSchwarzMap_strictDepolarizingChannel normalizedTraceFinTwo_faithful
      normalizedTraceFinTwo_strictDepolarizingChannel
    rw [hiff, ker_strictDepolarizingChannel_sub_one]
    ext T
    rw [Submodule.mem_span_singleton, LinearMap.mem_range]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, ?_⟩⟩
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one, hc]
    · rw [← hc, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
  exact ⟨h1, hirr⟩

end SwapDecoherenceWitness

end CStarAlgebra
