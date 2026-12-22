module

public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Data.ZMod.Pow

/-!
# Commuting Torsion Unitaries, Joint Spectral Bijection, and Character Pushforwards

This module establishes the discrete joint spectral bijection between finite families of pairwise
commuting $d$-torsion unitary operators and $(\mathbb{Z}/d\mathbb{Z})^I$-indexed projective
measurements on finite-dimensional complex inner product spaces, together with pushed-forward
spectral decompositions and Born-rule certainty criteria (both for `bornFinsupp` and `PMF.pure`)
for commutative operator products indexed by additive homomorphisms.

## Main declarations

- `QuantumInformation.IsCommutingTorsionUnitary`,
  `QuantumInformation.exists_isCommutingTorsionUnitary`,
  `QuantumInformation.exists_not_isCommutingTorsionUnitary`: predicate asserting that an
  $I$-indexed family $U : I \to (H \to_{\mathbb{C}} H)$ consists of commuting unitary operators
  with $U_i^d = 1$, together with positive and negative separation witnesses on nontrivial
  carriers.
- `QuantumInformation.unitaryOfProjectiveMeasurement`, `QuantumInformation.spectralProjSingle`,
  `QuantumInformation.jointSpectralProj`, `QuantumInformation.projectiveMeasurementOfUnitary`,
  `QuantumInformation.commutingTorsionUnitaryEquiv`: joint spectral bijection between commuting
  $d$-torsion unitary families and $(I \to \mathrm{ZMod}\,d)$-indexed projective measurements.
- `QuantumInformation.stdPrimitiveRoot`, `QuantumInformation.commutingTorsionUnitaryStdEquiv`:
  standard primitive root $\omega_d = \exp(2\pi i / d)$ and specialization of the bijection.
- `QuantumInformation.commutingTorsionUnitaryProd`,
  `QuantumInformation.IsCommutingTorsionUnitary.commutingTorsionUnitaryProd_eq_sum_mapDomain`,
  `QuantumInformation.IsCommutingTorsionUnitary.commutingTorsionUnitaryProd_eq_smul_one_iff`,
  `QuantumInformation.IsCommutingTorsionUnitary.bornFinsupp_mapDomain_eq_single`,
  `QuantumInformation.IsCommutingTorsionUnitary.bornPMF_mapDomain_eq_pure`: commutative operator
  product $U^\alpha = \prod_{i \in I} U_i^{\alpha(e_i)}$, pushed-forward spectral synthesis,
  projector certainty equivalence, and `Finsupp.single` / `PMF.pure` Born certainty corollaries.
-/

@[expose] public section

open scoped InnerProductSpace

namespace QuantumInformation

private lemma set_pairwise_on_commute {ι M : Type*} [Mul M] (t : Finset ι) (g : ι → M)
    (h : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → Commute (g i) (g j)) :
    (t : Set ι).Pairwise (Function.onFun Commute g) := h

private lemma isPrimitiveRoot_star_eq_inv {d : ℕ} [NeZero d] {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    star ω = ω⁻¹ :=
  (Complex.inv_eq_conj (hω.norm'_eq_one (NeZero.ne d))).symm

private lemma sum_zmod_pow_of_isPrimitiveRoot {d : ℕ} [NeZero d] {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) (a : ZMod d) :
    ∑ k : ZMod d, ω ^ (k * a).val = if a = 0 then (d : ℂ) else 0 := by
  classical
  simpa [AddChar.zmodChar_apply, ZMod.card] using
    AddChar.sum_mulShift a (AddChar.zmodChar_primitive_of_primitive_root d hω)

private lemma isStarProjection_noncommProd {R ι : Type*} [Semiring R] [StarRing R] (t : Finset ι)
    (p : ι → R) (hcomm : (t : Set ι).Pairwise (Function.onFun Commute p))
    (hp : ∀ i ∈ t, IsStarProjection (p i)) : IsStarProjection (t.noncommProd p hcomm) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.noncommProd_insert_of_notMem t a p hcomm ha]
    exact (hp a (Finset.mem_insert_self a t)).mul
      (ih _ (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)))
      (Finset.noncommProd_commute t p _ (p a) fun x hx ↦
        hcomm (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hx) (fun hax ↦ ha (hax ▸ hx)))

private lemma noncommProd_sum_zmod {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    {d : ℕ} [NeZero d] (t : Finset ι) (f : ι → ZMod d → R)
    (hcomm : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    t.noncommProd (fun i ↦ ∑ a : ZMod d, f i a)
      (set_pairwise_on_commute t _ fun i hi j hj hij ↦ Commute.sum_left _ _ _ fun a _ ↦
        Commute.sum_right _ _ _ fun b _ ↦ hcomm i hi j hj hij a b) =
      ∑ s ∈ Fintype.piFinset (fun i : ι ↦ if i ∈ t then Finset.univ else {0}),
        t.noncommProd (fun i ↦ f i (s i))
          (set_pairwise_on_commute t _ fun i hi j hj hij ↦ hcomm i hi j hj hij (s i) (s j)) := by
  induction t using Finset.induction_on with
  | empty =>
    have hpi : Fintype.piFinset
        (fun i : ι ↦ if i ∈ (∅ : Finset ι) then Finset.univ else {(0 : ZMod d)}) =
        {(fun _ ↦ 0)} := by ext s; simp [funext_iff]
    rw [Finset.noncommProd_empty, hpi, Finset.sum_singleton, Finset.noncommProd_empty]
  | @insert k t hk ih =>
    rw [Finset.noncommProd_insert_of_notMem t k _ _ hk,
      ih (fun i hi j hj hij a b ↦
        hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij a b),
      Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Function.update p.2 k p.1)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun s hs ↦ ?_) (fun p _ ↦ ?_)
    · rw [Finset.mem_product] at hp
      exact Fintype.mem_piFinset.mpr fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp
        · simpa [hik] using (Fintype.mem_piFinset.mp hp.2) i
    · rw [Finset.mem_product] at hp₁ hp₂
      refine Prod.ext (by simpa using congr_fun heq k) (funext fun i ↦ ?_)
      by_cases hik : i = k
      · subst hik
        have h1 : p₁.2 i = 0 := by simpa [hk] using (Fintype.mem_piFinset.mp hp₁.2) i
        have h2 : p₂.2 i = 0 := by simpa [hk] using (Fintype.mem_piFinset.mp hp₂.2) i
        rw [h1, h2]
      · simpa [hik] using congr_fun heq i
    · refine ⟨(s k, Function.update s k 0), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.mpr fun i ↦ ?_⟩, by ext i; by_cases hik : i = k <;> simp [hik]⟩
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simpa [hik] using (Fintype.mem_piFinset.mp hs) i
    · rw [Finset.noncommProd_insert_of_notMem t k _ _ hk, Function.update_self]
      congr 1; refine Finset.noncommProd_congr rfl (fun i hi ↦ ?_) _
      rw [Function.update_of_ne (fun h : i = k ↦ hk (h ▸ hi))]

private lemma noncommProd_univ_sum_zmod {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    {d : ℕ} [NeZero d] (f : ι → ZMod d → R)
    (hcomm : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) :
    Finset.univ.noncommProd (fun i ↦ ∑ a : ZMod d, f i a)
      (set_pairwise_on_commute Finset.univ _ fun i _ j _ hij ↦ Commute.sum_left _ _ _ fun a _ ↦
        Commute.sum_right _ _ _ fun b _ ↦ hcomm i j hij a b) =
      ∑ s : ι → ZMod d, Finset.univ.noncommProd (fun i ↦ f i (s i))
        (set_pairwise_on_commute Finset.univ _ fun i _ j _ hij ↦ hcomm i j hij (s i) (s j)) := by
  simpa using noncommProd_sum_zmod Finset.univ f (fun i _ j _ hij a b ↦ hcomm i j hij a b)

private lemma addMonoidHom_pi_eq_sum {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ} [NeZero d]
    (α : (I → ZMod d) →+ ZMod d) (s : I → ZMod d) :
    α s = ∑ i : I, s i * α (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single s]
  rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : Pi.single i (s i) = (s i).val • (Pi.single i 1 : I → ZMod d) := by
    ext j; by_cases hij : j = i <;> simp [hij, nsmul_eq_mul]
  rw [h, map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]

section ModuleSpectral

variable {H : Type*} [AddCommMonoid H] [Module ℂ H]

/-- Spectral synthesis map sending a finitely supported family
$P : (I \to \mathrm{ZMod}\,d) \to_0 (H \to_{\mathbb{C}} H)$ and $\omega \in \mathbb{C}$ to
$U_i = \sum_{s \in \mathrm{supp}(P)} \omega^{s(i).\mathrm{val}}\,P(s)$. -/
noncomputable def unitaryOfProjectiveMeasurement {I : Type*} {d : ℕ} (ω : ℂ)
    (P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)) (i : I) : H →ₗ[ℂ] H :=
  P.sum (fun s T ↦ (ω ^ (s i).val) • T)

/-- Unfolding identity for `unitaryOfProjectiveMeasurement` as a function on $I$. -/
lemma unitaryOfProjectiveMeasurement_def {I : Type*} {d : ℕ} (ω : ℂ)
    (P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)) :
    unitaryOfProjectiveMeasurement ω P = fun i ↦ P.sum (fun s T ↦ (ω ^ (s i).val) • T) := rfl

/-- Pointwise spectral synthesis formula for `unitaryOfProjectiveMeasurement` at $i \in I$. -/
@[simp, grind =] lemma unitaryOfProjectiveMeasurement_apply {I : Type*} {d : ℕ} (ω : ℂ)
    (P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)) (i : I) :
    unitaryOfProjectiveMeasurement ω P i = P.sum (fun s T ↦ (ω ^ (s i).val) • T) := rfl

/-- Over a finite decidable index type $I$, `unitaryOfProjectiveMeasurement` expands as the full
sum over $s : I \to \mathrm{ZMod}\,d$. -/
lemma unitaryOfProjectiveMeasurement_apply_eq_sum_univ {I : Type*} [Fintype I] [DecidableEq I]
    {d : ℕ} [NeZero d] (ω : ℂ) (P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)) (i : I) :
    unitaryOfProjectiveMeasurement ω P i = ∑ s : I → ZMod d, (ω ^ (s i).val) • P s := by
  rw [unitaryOfProjectiveMeasurement_apply]; exact Finsupp.sum_fintype P _ (fun _ ↦ smul_zero _)

section SingleProjector

variable {d : ℕ} [NeZero d]

/-- Discrete Fourier spectral projector $\Pi_\omega(u, a) = d^{-1} \sum_{k : \mathrm{ZMod}\,d}
\omega^{(-k \cdot a).\mathrm{val}}\,u^{k.\mathrm{val}}$ of $u : H \to_{\mathbb{C}} H$ at
$a \in \mathrm{ZMod}\,d$ ($d \ne 0$). -/
noncomputable def spectralProjSingle (ω : ℂ) (u : H →ₗ[ℂ] H) (a : ZMod d) : H →ₗ[ℂ] H :=
  (d : ℂ)⁻¹ • ∑ k : ZMod d, (ω ^ (-k * a).val) • (u ^ k.val)

/-- Unfolding identity for `spectralProjSingle` as a function of $a \in \mathrm{ZMod}\,d$. -/
lemma spectralProjSingle_def (ω : ℂ) (u : H →ₗ[ℂ] H) :
    spectralProjSingle (d := d) ω u =
      fun a ↦ (d : ℂ)⁻¹ • ∑ k : ZMod d, (ω ^ (-k * a).val) • (u ^ k.val) := rfl

/-- Discrete Fourier expansion of `spectralProjSingle` at $a \in \mathrm{ZMod}\,d$. -/
@[simp, grind =] lemma spectralProjSingle_apply (ω : ℂ) (u : H →ₗ[ℂ] H) (a : ZMod d) :
    spectralProjSingle ω u a = (d : ℂ)⁻¹ • ∑ k : ZMod d, (ω ^ (-k * a).val) • (u ^ k.val) := rfl

/-- Any operator $B$ commuting with $u$ commutes with `spectralProjSingle ω u a`. -/
lemma commute_spectralProjSingle (ω : ℂ) {u B : H →ₗ[ℂ] H} (hcomm : Commute u B) (a : ZMod d) :
    Commute (spectralProjSingle ω u a) B := by
  rw [spectralProjSingle_apply]
  exact (Commute.sum_left _ _ _ fun k _ ↦ (hcomm.pow_left k.val).smul_left _).smul_left _

/-- Eigenprojector multiplication identity: if $\omega$ is a primitive $d$-th root of unity and
$u^d = 1$, then $u\,\Pi_\omega(u, a) = \omega^{a.\mathrm{val}}\,\Pi_\omega(u, a)$. -/
lemma mul_spectralProjSingle_left {ω : ℂ} (hω : IsPrimitiveRoot ω d) {u : H →ₗ[ℂ] H}
    (hu_pow : u ^ d = 1) (a : ZMod d) :
    u * spectralProjSingle ω u a = (ω ^ a.val) • spectralProjSingle ω u a := by
  have hbij (k : ZMod d) : u * ((ω ^ (-k * a).val) • u ^ k.val) =
      (ω ^ a.val) • ((ω ^ (-(k + 1) * a).val) • u ^ (k + 1).val) := by
    have hu_k : u * u ^ k.val = u ^ (k + 1).val := by
      rw [add_comm, TauCeti.pow_val_add hu_pow, TauCeti.pow_val_one hu_pow]
    have hω_k : ω ^ (-k * a).val = ω ^ a.val * ω ^ (-(k + 1) * a).val := by
      rw [← TauCeti.pow_val_add hω.pow_eq_one]; congr 2; ring
    rw [mul_smul_comm, hu_k, smul_smul, ← hω_k]
  calc
    u * spectralProjSingle ω u a
      = (d : ℂ)⁻¹ • ∑ k : ZMod d, u * ((ω ^ (-k * a).val) • u ^ k.val) := by
        rw [spectralProjSingle_apply, mul_smul_comm, Finset.mul_sum]
    _ = (ω ^ a.val) • ((d : ℂ)⁻¹ • ∑ k : ZMod d, (ω ^ (-(k + 1) * a).val) • u ^ (k + 1).val) := by
        simp_rw [hbij]; rw [← Finset.smul_sum, smul_comm]
    _ = (ω ^ a.val) • spectralProjSingle ω u a := by
        rw [spectralProjSingle_apply]; congr 2
        exact Equiv.sum_comp (Equiv.addRight (1 : ZMod d)) fun k ↦ (ω ^ (-k * a).val) • u ^ k.val

/-- Pairwise orthogonality and idempotence: $\Pi_\omega(u, a)\,\Pi_\omega(u, b) =
\delta_{a, b}\,\Pi_\omega(u, a)$ when $\omega$ is a primitive $d$-th root of unity and $u^d = 1$. -/
lemma spectralProjSingle_mul_spectralProjSingle {ω : ℂ} (hω : IsPrimitiveRoot ω d) {u : H →ₗ[ℂ] H}
    (hu_pow : u ^ d = 1) (a b : ZMod d) :
    spectralProjSingle ω u a * spectralProjSingle ω u b =
      if a = b then spectralProjSingle ω u a else 0 := by
  classical
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpow_mul (m : ℕ) :
      u ^ m * spectralProjSingle ω u b = (ω ^ (m * b.val)) • spectralProjSingle ω u b := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ih, mul_smul_comm, mul_spectralProjSingle_left hω hu_pow b,
        smul_smul, mul_comm (ω ^ (m * b.val)), ← pow_add]
      congr 2; ring
  calc
    spectralProjSingle ω u a * spectralProjSingle ω u b
      = (d : ℂ)⁻¹ • ∑ k : ZMod d, (ω ^ (-k * a).val) • (u ^ k.val * spectralProjSingle ω u b) := by
        nth_rw 1 [spectralProjSingle_apply]; rw [smul_mul_assoc, Finset.sum_mul]
        exact congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ smul_mul_assoc _ _ _)
    _ = ((d : ℂ)⁻¹ * ∑ k : ZMod d, ω ^ (k * (b - a)).val) • spectralProjSingle ω u b := by
        simp_rw [hpow_mul, smul_smul, ← Finset.sum_smul, smul_smul]
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_mul, ← TauCeti.pow_val_mul hω.pow_eq_one k b,
          ← TauCeti.pow_val_add hω.pow_eq_one]
        congr 2; ring
    _ = if a = b then spectralProjSingle ω u a else 0 := by
        rw [sum_zmod_pow_of_isPrimitiveRoot hω (b - a)]
        by_cases hab : a = b
        · subst hab; simp [inv_mul_cancel₀ hd_ne]
        · simp [hab, sub_ne_zero.mpr (Ne.symm hab)]

/-- Completeness of single-operator spectral projectors: for a primitive $d$-th root of unity
$\omega$ and any $u : H \to_{\mathbb{C}} H$, $\sum_{a : \mathrm{ZMod}\,d} \Pi_\omega(u, a) = 1$. -/
lemma sum_spectralProjSingle_eq_one {ω : ℂ} (hω : IsPrimitiveRoot ω d) (u : H →ₗ[ℂ] H) :
    ∑ a : ZMod d, spectralProjSingle ω u a = 1 := by
  classical
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  simp_rw [spectralProjSingle_apply, ← Finset.smul_sum]
  rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  have hterm (k : ZMod d) : (∑ a : ZMod d, ω ^ (-k * a).val) • u ^ k.val =
      if k = 0 then (d : ℂ) • (1 : H →ₗ[ℂ] H) else 0 := by
    have hsum : ∑ a : ZMod d, ω ^ (-k * a).val = if -k = 0 then (d : ℂ) else 0 := by
      simp_rw [mul_comm (-k)]; exact sum_zmod_pow_of_isPrimitiveRoot hω (-k)
    rw [hsum]; by_cases hk : k = 0
    · subst hk; simp
    · simp [hk, neg_ne_zero.mpr hk]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul,
    inv_mul_cancel₀ hd_ne, one_smul]

/-- Single-operator spectral reconstruction: for a primitive $d$-th root of unity $\omega$ and
$u^d = 1$, $\sum_{a : \mathrm{ZMod}\,d} \omega^{a.\mathrm{val}}\,\Pi_\omega(u, a) = u$. -/
lemma sum_smul_spectralProjSingle_eq_self {ω : ℂ} (hω : IsPrimitiveRoot ω d) {u : H →ₗ[ℂ] H}
    (hu_pow : u ^ d = 1) : ∑ a : ZMod d, (ω ^ a.val) • spectralProjSingle ω u a = u := by
  calc
    ∑ a : ZMod d, (ω ^ a.val) • spectralProjSingle ω u a
      = ∑ a : ZMod d, u * spectralProjSingle ω u a :=
        Finset.sum_congr rfl fun a _ ↦ (mul_spectralProjSingle_left hω hu_pow a).symm
    _ = u * ∑ a : ZMod d, spectralProjSingle ω u a := (Finset.mul_sum _ _ _).symm
    _ = u := by rw [sum_spectralProjSingle_eq_one hω u, mul_one]

end SingleProjector

end ModuleSpectral

/-- Standard complex exponential $\omega_d = \exp(2\pi i / d) \in \mathbb{C}$, which is a
primitive $d$-th root of unity when $d \ne 0$ (and equals $1$ at $d = 0$). -/
noncomputable def stdPrimitiveRoot (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- Unfolding identity for `stdPrimitiveRoot`. -/
lemma stdPrimitiveRoot_def (d : ℕ) :
    stdPrimitiveRoot d = Complex.exp (2 * Real.pi * Complex.I / d) := rfl

/-- Evaluation of `stdPrimitiveRoot` at $d = 0$. -/
@[simp, grind =] lemma stdPrimitiveRoot_zero : stdPrimitiveRoot 0 = 1 := by
  simp [stdPrimitiveRoot_def]

/-- Evaluation of `stdPrimitiveRoot` at $d = 1$. -/
@[simp, grind =] lemma stdPrimitiveRoot_one : stdPrimitiveRoot 1 = 1 := by
  simp [stdPrimitiveRoot_def, Complex.exp_two_pi_mul_I]

/-- Unit-modulus identity $\|\omega_d\| = 1$ for every $d \in \mathbb{N}$. -/
@[simp, grind =] lemma norm_stdPrimitiveRoot (d : ℕ) : ‖stdPrimitiveRoot d‖ = 1 := by
  rw [stdPrimitiveRoot_def]
  have h : 2 * Real.pi * Complex.I / (d : ℂ) = ((2 * Real.pi / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- When $d \ne 0$, `stdPrimitiveRoot d` is a primitive $d$-th root of unity in $\mathbb{C}$. -/
lemma isPrimitiveRoot_stdPrimitiveRoot (d : ℕ) [NeZero d] :
    IsPrimitiveRoot (stdPrimitiveRoot d) d := Complex.isPrimitiveRoot_exp d (NeZero.ne d)

/-- For $d > 1$, the standard primitive $d$-th root of unity $\exp(2\pi i / d)$ is not $1$. -/
lemma stdPrimitiveRoot_ne_one {d : ℕ} (hd : 1 < d) : stdPrimitiveRoot d ≠ 1 := by
  let _ : NeZero d := ⟨(zero_lt_one.trans hd).ne'⟩
  exact (isPrimitiveRoot_stdPrimitiveRoot d).ne_one hd

section HilbertSpaceTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- An $I$-indexed family $U : I \to (H \to_{\mathbb{C}} H)$ on a finite-dimensional complex inner
product space $H$ is a commuting $d$-torsion unitary family if each $U_i$ is unitary, $U_i^d = 1$,
and $U_i$ commutes with $U_j$ for all $i, j \in I$. -/
def IsCommutingTorsionUnitary {I : Type*} (d : ℕ) (U : I → (H →ₗ[ℂ] H)) : Prop :=
  (∀ i, U i ∈ unitary (H →ₗ[ℂ] H)) ∧ (∀ i, U i ^ d = 1) ∧ (∀ i j, Commute (U i) (U j))

/-- Unfolding characterization of `IsCommutingTorsionUnitary`. -/
@[simp, grind =] lemma isCommutingTorsionUnitary_iff {I : Type*} (d : ℕ) (U : I → (H →ₗ[ℂ] H)) :
    IsCommutingTorsionUnitary d U ↔
      (∀ i, U i ∈ unitary (H →ₗ[ℂ] H)) ∧ (∀ i, U i ^ d = 1) ∧ (∀ i j, Commute (U i) (U j)) :=
  Iff.rfl

/-- Every operator in a commuting $d$-torsion unitary family belongs to `unitary (H →ₗ[ℂ] H)`. -/
lemma IsCommutingTorsionUnitary.mem_unitary {I : Type*} {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (i : I) : U i ∈ unitary (H →ₗ[ℂ] H) := hU.1 i

/-- Every operator in a commuting $d$-torsion unitary family satisfies $U_i^d = 1$. -/
lemma IsCommutingTorsionUnitary.pow_eq_one {I : Type*} {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (i : I) : U i ^ d = 1 := hU.2.1 i

/-- Any two operators in a commuting $d$-torsion unitary family commute. -/
lemma IsCommutingTorsionUnitary.commute {I : Type*} {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (i j : I) : Commute (U i) (U j) := hU.2.2 i j

/-- Arbitrary natural powers $U_i^m$ and $U_j^n$ in a commuting $d$-torsion unitary family
commute. -/
lemma IsCommutingTorsionUnitary.commute_pow {I : Type*} {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (i j : I) (m n : ℕ) : Commute (U i ^ m) (U j ^ n) :=
  ((hU.commute i j).pow_left m).pow_right n

/-- The constant identity family $i \mapsto 1$ is a commuting $d$-torsion unitary family. -/
lemma isCommutingTorsionUnitary_const_one {I : Type*} (d : ℕ) :
    IsCommutingTorsionUnitary d (fun _ : I ↦ (1 : H →ₗ[ℂ] H)) :=
  ⟨fun _ ↦ Submonoid.one_mem _, fun _ ↦ one_pow d, fun _ _ ↦ Commute.one_left 1⟩

/-- On a nontrivial Hilbert space $H$ over a nonempty index type $I$, the zero operator family is
not a commuting $d$-torsion unitary family. -/
lemma not_isCommutingTorsionUnitary_zero [Nontrivial H] {I : Type*} [Nonempty I] (d : ℕ) :
    ¬ IsCommutingTorsionUnitary d (0 : I → (H →ₗ[ℂ] H)) := by
  intro h; obtain ⟨i⟩ := ‹Nonempty I›
  have hmem := Unitary.star_mul_self_of_mem (h.mem_unitary i)
  simp only [Pi.zero_apply, star_zero, zero_mul] at hmem; exact zero_ne_one hmem

private lemma mul_finsupp_sum_smul_of_isProjectiveMeasurement {U : Type*}
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (f g : U → ℂ) :
    P.sum (fun u T ↦ f u • T) * P.sum (fun v T ↦ g v • T) =
      P.sum (fun u T ↦ (f u * g u) • T) := by
  classical
  dsimp only [Finsupp.sum]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single u]
  · rw [smul_mul_smul_comm, (hP.isStarProjection u).isIdempotentElem.eq]
  · intro v _ hvu; rw [smul_mul_smul_comm, hP.mul_eq_zero_of_ne hvu.symm, smul_zero]
  · exact fun hu' ↦ absurd hu hu'

private lemma pow_finsupp_sum_smul_of_isProjectiveMeasurement {U : Type*}
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (f : U → ℂ) (n : ℕ) :
    P.sum (fun u T ↦ f u • T) ^ n = P.sum (fun u T ↦ (f u ^ n) • T) := by
  induction n with
  | zero => simpa using hP.sum_eq_one.symm
  | succ n ih =>
    rw [pow_succ, ih, mul_finsupp_sum_smul_of_isProjectiveMeasurement hP]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [pow_succ]

private lemma star_finsupp_sum_smul_of_isProjectiveMeasurement {U : Type*}
    {P : U →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (f : U → ℂ) :
    star (P.sum (fun u T ↦ f u • T)) = P.sum (fun u T ↦ (star (f u)) • T) := by
  dsimp only [Finsupp.sum]; rw [star_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [star_smul, (hP.isStarProjection u).isSelfAdjoint.star_eq]

/-- If $\omega \in \mathbb{C}$ is a primitive $d$-th root of unity and $P$ is an
$(I \to \mathrm{ZMod}\,d)$-indexed projective measurement, then
`unitaryOfProjectiveMeasurement ω P` is a commuting $d$-torsion unitary family. -/
theorem isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement {I : Type*} {d : ℕ} [NeZero d]
    {ω : ℂ} (hω : IsPrimitiveRoot ω d) {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)}
    (hP : IsProjectiveMeasurement P) :
    IsCommutingTorsionUnitary d (unitaryOfProjectiveMeasurement ω P) := by
  have hstar_ω := isPrimitiveRoot_star_eq_inv hω
  have hne := hω.ne_zero (NeZero.ne d)
  refine ⟨fun i ↦ Unitary.mem_iff.mpr ⟨?_, ?_⟩, fun i ↦ ?_, fun i j ↦ ?_⟩ <;>
    simp only [Commute, SemiconjBy, unitaryOfProjectiveMeasurement_apply,
      star_finsupp_sum_smul_of_isProjectiveMeasurement hP,
      mul_finsupp_sum_smul_of_isProjectiveMeasurement hP,
      pow_finsupp_sum_smul_of_isProjectiveMeasurement hP]
  · simpa [star_pow, hstar_ω, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hne)] using hP.sum_eq_one
  · simpa [star_pow, hstar_ω, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hne)] using hP.sum_eq_one
  · have hd (s : I → ZMod d) : (ω ^ (s i).val) ^ d = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    simpa [hd] using hP.sum_eq_one
  · exact Finsupp.sum_congr fun _ _ ↦ by rw [mul_comm]

/-- For a $d$-torsion unitary operator $u$ on $H$ and a primitive $d$-th root of unity $\omega$,
each $\Pi_\omega(u, a)$ is a self-adjoint projection (`IsStarProjection`). -/
lemma isStarProjection_spectralProjSingle {d : ℕ} [NeZero d] {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {u : H →ₗ[ℂ] H} (hu_unit : u ∈ unitary (H →ₗ[ℂ] H))
    (hu_pow : u ^ d = 1) (a : ZMod d) : IsStarProjection (spectralProjSingle ω u a) := by
  rw [isStarProjection_iff]
  refine ⟨by rw [IsIdempotentElem, spectralProjSingle_mul_spectralProjSingle hω hu_pow a a,
    ite_eq_left rfl], ?_⟩
  rw [IsSelfAdjoint, spectralProjSingle_apply, star_smul, star_sum]
  have hd_star : star ((d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by simp
  rw [hd_star]; congr 1
  have hstar_term (k : ZMod d) :
      star ((ω ^ (-k * a).val) • u ^ k.val) = (ω ^ (-(-k) * a).val) • u ^ (-k).val := by
    rw [star_smul, star_pow, isPrimitiveRoot_star_eq_inv hω, inv_pow, neg_neg]; congr 1
    · refine inv_eq_of_mul_eq_one_right ?_
      rw [← TauCeti.pow_val_add hω.pow_eq_one, neg_mul, neg_add_cancel, ZMod.val_zero,
        pow_zero]
    · exact left_inv_eq_right_inv (Unitary.star_mul_self_of_mem (pow_mem hu_unit k.val))
        (by rw [← TauCeti.pow_val_add hu_pow, add_neg_cancel, ZMod.val_zero, pow_zero])
  simp_rw [hstar_term]
  exact Equiv.sum_comp (Equiv.neg (ZMod d)) fun k ↦ (ω ^ (-k * a).val) • u ^ k.val

/-- All single-operator spectral projectors $\Pi_\omega(U_i, a)$ and $\Pi_\omega(U_j, b)$ of a
commuting $d$-torsion unitary family pairwise commute. -/
lemma IsCommutingTorsionUnitary.commute_spectralProjSingle {I : Type*} {d : ℕ} [NeZero d] (ω : ℂ)
    {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U) (i j : I) (a b : ZMod d) :
    Commute (spectralProjSingle ω (U i) a) (spectralProjSingle ω (U j) b) :=
  QuantumInformation.commute_spectralProjSingle ω
    (QuantumInformation.commute_spectralProjSingle ω (hU.commute j i) b).symm a

private lemma noncommProd_finsupp_sum_smul_of_isProjectiveMeasurement {V ι : Type*}
    {P : V →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) (t : Finset ι) (c : ι → V → ℂ)
    (hcomm : (t : Set ι).Pairwise (Function.onFun Commute fun i ↦ P.sum (fun v T ↦ c i v • T))) :
    t.noncommProd (fun i ↦ P.sum (fun v T ↦ c i v • T)) hcomm =
      P.sum (fun v T ↦ (∏ i ∈ t, c i v) • T) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hP.sum_eq_one.symm
  | @insert k t hk ih =>
    rw [Finset.noncommProd_insert_of_notMem t k _ hcomm hk,
      ih (hcomm.mono (Finset.coe_subset.mpr (Finset.subset_insert k t))),
      mul_finsupp_sum_smul_of_isProjectiveMeasurement hP]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [Finset.prod_insert hk]

private lemma eq_single_one_of_apply_eq_one {U : Type*} {Q : U →₀ (H →ₗ[ℂ] H)}
    (hQ : IsProjectiveMeasurement Q) {c : U} (hQc : Q c = 1) : Q = Finsupp.single c 1 := by
  classical
  ext a : 1; by_cases hac : a = c
  · subst hac; simp [hQc]
  · simp only [Finsupp.single_eq_of_ne hac]; simpa [hQc] using hQ.mul_eq_zero_of_ne hac

private lemma sum_root_smul_eq_smul_one_iff {d : ℕ} [NeZero d] {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {Q : ZMod d →₀ (H →ₗ[ℂ] H)} (hQ : IsProjectiveMeasurement Q)
    (c : ZMod d) :
    Q.sum (fun a T ↦ (ω ^ a.val) • T) = (ω ^ c.val) • (1 : H →ₗ[ℂ] H) ↔ Q c = 1 := by
  classical
  refine ⟨fun hEq ↦ ?_, fun hQc ↦ ?_⟩
  · have hdiff (a : ZMod d) (hac : a ≠ c) : Q a = 0 := by
      have hmul_a := congr_arg (· * Q a) hEq
      rw [Finsupp.sum_fintype Q _ (fun _ ↦ smul_zero _), Finset.sum_mul,
        Finset.sum_eq_single a
          (fun b _ hba ↦ by rw [smul_mul_assoc, hQ.mul_eq_zero_of_ne hba, smul_zero])
          (fun ha ↦ absurd (Finset.mem_univ a) ha),
        smul_mul_assoc, (hQ.isStarProjection a).isIdempotentElem.eq,
        smul_mul_assoc, one_mul] at hmul_a
      have hsub : (ω ^ a.val - ω ^ c.val) • Q a = 0 := by rw [sub_smul, hmul_a, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left fun hzero ↦ hac (ZMod.val_injective d
        (hω.pow_inj (ZMod.val_lt a) (ZMod.val_lt c) (sub_eq_zero.mp hzero)))
    have hsum := hQ.sum_univ_eq_one
    rwa [Finset.sum_eq_single c (fun a _ hac ↦ hdiff a hac)
      (fun hc ↦ absurd (Finset.mem_univ c) hc)] at hsum
  · rw [eq_single_one_of_apply_eq_one hQ hQc]; exact Finsupp.sum_single_index (smul_zero _)

section FiniteJointSpectral

variable {I : Type*} [Fintype I] {d : ℕ} [NeZero d]

/-- Simultaneous joint spectral projector
$\Pi_{\omega, U}(s) = \prod_{i \in I} \Pi_\omega(U_i, s_i)$ when $U$ is a commuting $d$-torsion
unitary family ($d \ne 0$), and $0$ otherwise. -/
noncomputable def jointSpectralProj (ω : ℂ) (U : I → (H →ₗ[ℂ] H)) (s : I → ZMod d) : H →ₗ[ℂ] H := by
  classical
  exact if hU : IsCommutingTorsionUnitary d U then
    Finset.univ.noncommProd (fun i : I ↦ spectralProjSingle ω (U i) (s i))
      (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s i) (s j))
  else 0

/-- Unfolding identity for `jointSpectralProj` under any decidability instance on
`IsCommutingTorsionUnitary d U`. -/
lemma jointSpectralProj_def (ω : ℂ) (U : I → (H →ₗ[ℂ] H)) (s : I → ZMod d)
    [Decidable (IsCommutingTorsionUnitary d U)] :
    jointSpectralProj ω U s =
      if hU : IsCommutingTorsionUnitary d U then
        Finset.univ.noncommProd (fun i : I ↦ spectralProjSingle ω (U i) (s i))
          (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s i) (s j))
      else 0 := by
  dsimp only [jointSpectralProj]; split_ifs <;> rfl

/-- When $U$ is a commuting $d$-torsion unitary family, `jointSpectralProj ω U s` equals
$\prod_{i \in I} \Pi_\omega(U_i, s_i)$. -/
lemma jointSpectralProj_of_isCommutingTorsionUnitary (ω : ℂ) {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (s : I → ZMod d) :
    jointSpectralProj ω U s =
      Finset.univ.noncommProd (fun i : I ↦ spectralProjSingle ω (U i) (s i))
        (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s i) (s j)) := by
  classical rw [jointSpectralProj_def]; split_ifs; rfl

/-- When $U$ is not a commuting $d$-torsion unitary family, `jointSpectralProj ω U s` vanishes. -/
lemma jointSpectralProj_of_not_isCommutingTorsionUnitary (ω : ℂ) {U : I → (H →ₗ[ℂ] H)}
    (hU : ¬ IsCommutingTorsionUnitary d U) (s : I → ZMod d) :
    jointSpectralProj ω U s = 0 := by
  classical rw [jointSpectralProj_def, dite_eq_right_iff.mpr fun h ↦ absurd h hU]

/-- Joint spectral decomposition map sending $U : I \to (H \to_{\mathbb{C}} H)$ to the finitely
supported family of joint eigenspace projectors on $I \to \mathrm{ZMod}\,d$ ($d \ne 0$). -/
noncomputable def projectiveMeasurementOfUnitary (ω : ℂ) (U : I → (H →ₗ[ℂ] H)) :
    (I → ZMod d) →₀ (H →ₗ[ℂ] H) :=
  Finsupp.equivFunOnFinite.symm (jointSpectralProj ω U)

/-- Unfolding identity of `projectiveMeasurementOfUnitary` via `Finsupp.equivFunOnFinite`. -/
lemma projectiveMeasurementOfUnitary_def (ω : ℂ) (U : I → (H →ₗ[ℂ] H)) :
    projectiveMeasurementOfUnitary (d := d) ω U =
      Finsupp.equivFunOnFinite.symm (jointSpectralProj (d := d) ω U) := rfl

/-- Pointwise evaluation of `projectiveMeasurementOfUnitary` as `jointSpectralProj`. -/
@[simp, grind =] lemma projectiveMeasurementOfUnitary_apply (ω : ℂ) (U : I → (H →ₗ[ℂ] H))
    (s : I → ZMod d) : projectiveMeasurementOfUnitary ω U s = jointSpectralProj ω U s := rfl

/-- If $\omega$ is a primitive $d$-th root of unity and $U$ is a commuting $d$-torsion unitary
family, then `projectiveMeasurementOfUnitary ω U` is a projective measurement. -/
theorem isProjectiveMeasurement_projectiveMeasurementOfUnitary {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U) :
    IsProjectiveMeasurement (projectiveMeasurementOfUnitary (d := d) ω U) := by
  classical
  rw [isProjectiveMeasurement_iff]
  refine ⟨fun s ↦ ?_, fun s s' hss' ↦ ?_, ?_⟩
  · rw [projectiveMeasurementOfUnitary_apply, jointSpectralProj_of_isCommutingTorsionUnitary ω hU]
    exact isStarProjection_noncommProd Finset.univ _ _ fun i _ ↦
      isStarProjection_spectralProjSingle hω (hU.mem_unitary i) (hU.pow_eq_one i) (s i)
  · rw [projectiveMeasurementOfUnitary_apply, projectiveMeasurementOfUnitary_apply,
      jointSpectralProj_of_isCommutingTorsionUnitary ω hU,
      jointSpectralProj_of_isCommutingTorsionUnitary ω hU,
      ← Finset.noncommProd_mul_distrib _ _ _ _
        (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s' i) (s j))]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hss'
    rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i₀), Pi.mul_apply,
      spectralProjSingle_mul_spectralProjSingle hω (hU.pow_eq_one i₀) (s i₀) (s' i₀),
      ite_eq_right hi₀, zero_mul]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp_rw [projectiveMeasurementOfUnitary_apply,
      jointSpectralProj_of_isCommutingTorsionUnitary ω hU]
    have hcongr (s : I → ZMod d) :
        Finset.univ.noncommProd (fun i : I ↦ spectralProjSingle ω (U i) (s i))
          (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s i) (s j)) =
        Finset.univ.noncommProd (fun i : I ↦ spectralProjSingle ω (U i) (s i))
          (set_pairwise_on_commute Finset.univ _ fun i _ j _ _ ↦
            hU.commute_spectralProjSingle ω i j (s i) (s j)) := rfl
    simp_rw [hcongr]
    rw [← noncommProd_univ_sum_zmod (fun i a ↦ spectralProjSingle ω (U i) a)
      (fun i j _ a b ↦ hU.commute_spectralProjSingle ω i j a b)]
    exact (Finset.noncommProd_eq_pow_card Finset.univ _ _ 1
      (fun i _ ↦ sum_spectralProjSingle_eq_one hω (U i))).trans (one_pow _)

/-- Left-right inverse: synthesizing unitaries from the joint spectral decomposition of $U$
recovers $U$. -/
theorem unitaryOfProjectiveMeasurement_projectiveMeasurementOfUnitary {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U) :
    unitaryOfProjectiveMeasurement ω (projectiveMeasurementOfUnitary (d := d) ω U) = U := by
  classical
  ext i₀ : 1; rw [unitaryOfProjectiveMeasurement_apply_eq_sum_univ]
  simp_rw [projectiveMeasurementOfUnitary_apply,
    jointSpectralProj_of_isCommutingTorsionUnitary ω hU]
  let f (i : I) (a : ZMod d) : H →ₗ[ℂ] H :=
    if i = i₀ then (ω ^ a.val) • spectralProjSingle ω (U i) a else spectralProjSingle ω (U i) a
  have hcomm_f (i j : I) (_ : i ≠ j) (a b : ZMod d) : Commute (f i a) (f j b) := by
    have hc := hU.commute_spectralProjSingle ω i j a b; dsimp only [f]
    split_ifs <;> [exact (hc.smul_left _).smul_right _; exact hc.smul_left _;
      exact hc.smul_right _; exact hc]
  have hprod_eq (s : I → ZMod d) :
      (ω ^ (s i₀).val) • Finset.univ.noncommProd (fun i ↦ spectralProjSingle ω (U i) (s i))
        (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s i) (s j)) =
      Finset.univ.noncommProd (fun i ↦ f i (s i))
        (set_pairwise_on_commute Finset.univ _ fun i _ j _ hij ↦ hcomm_f i j hij (s i) (s j)) := by
    rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i₀),
      ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i₀) (fun i ↦ f i (s i)),
      ← smul_mul_assoc]
    exact congr_arg₂ _ (by simp [f])
      (Finset.noncommProd_congr rfl (fun i hi ↦ by simp [f, Finset.ne_of_mem_erase hi]) _)
  simp_rw [hprod_eq]
  rw [← noncommProd_univ_sum_zmod f hcomm_f,
    ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i₀)]
  have hi₀_sum : ∑ a : ZMod d, f i₀ a = U i₀ := by
    simpa [f] using sum_smul_spectralProjSingle_eq_self hω (hU.pow_eq_one i₀)
  have herase_one : (Finset.univ.erase i₀).noncommProd (fun i ↦ ∑ a : ZMod d, f i a)
      (set_pairwise_on_commute _ _ fun i _ j _ hij ↦ Commute.sum_left _ _ _ fun a _ ↦
        Commute.sum_right _ _ _ fun b _ ↦ hcomm_f i j hij a b) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun i hi ↦ by
      simpa [f, Finset.ne_of_mem_erase hi] using sum_spectralProjSingle_eq_one hω (U i)).trans
      (one_pow _)
  rw [hi₀_sum, herase_one, mul_one]

/-- Marginal spectral projector of a synthesized unitary: $\Pi_\omega(U_i(P), a)$ sums $P(s)$ over
the fiber $s(i) = a$. -/
lemma spectralProjSingle_unitaryOfProjectiveMeasurement [DecidableEq I] {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P)
    (i : I) (a : ZMod d) :
    spectralProjSingle ω (unitaryOfProjectiveMeasurement ω P i) a =
      ∑ s : I → ZMod d with s i = a, P s := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [spectralProjSingle_apply]
  have hpow (k : ZMod d) : unitaryOfProjectiveMeasurement ω P i ^ k.val =
      ∑ s : I → ZMod d, ((ω ^ (s i).val) ^ k.val) • P s := by
    rw [unitaryOfProjectiveMeasurement_apply, pow_finsupp_sum_smul_of_isProjectiveMeasurement hP]
    exact Finsupp.sum_fintype P _ (fun _ ↦ smul_zero _)
  simp_rw [hpow, Finset.smul_sum]; rw [Finset.sum_comm]
  have hterm (s : I → ZMod d) :
      ∑ k : ZMod d, (d : ℂ)⁻¹ • ((ω ^ (-k * a).val) • (((ω ^ (s i).val) ^ k.val) • P s)) =
        if s i = a then P s else 0 := by
    simp_rw [← Finset.smul_sum, smul_smul, ← Finset.sum_smul, smul_smul]
    have hexp (k : ZMod d) :
        ω ^ (-k * a).val * (ω ^ (s i).val) ^ k.val = ω ^ (k * (s i - a)).val := by
      rw [← TauCeti.pow_val_mul hω.pow_eq_one (s i) k,
        ← TauCeti.pow_val_add hω.pow_eq_one]; congr 2; ring
    simp_rw [hexp]; rw [sum_zmod_pow_of_isPrimitiveRoot hω (s i - a)]
    by_cases hsa : s i = a
    · simp [hsa, inv_mul_cancel₀ hd_ne]
    · simp [hsa, sub_ne_zero.mpr hsa]
  simp_rw [hterm, ← Finset.sum_filter]

/-- Right-left inverse: taking the joint spectral decomposition of the synthesized unitaries of $P$
recovers $P$. -/
theorem projectiveMeasurementOfUnitary_unitaryOfProjectiveMeasurement {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P) :
    projectiveMeasurementOfUnitary ω (unitaryOfProjectiveMeasurement ω P) = P := by
  classical
  have hU := isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω hP
  ext s : 1
  rw [projectiveMeasurementOfUnitary_apply, jointSpectralProj_of_isCommutingTorsionUnitary ω hU]
  have hInd (t : Finset I) :
      t.noncommProd (fun i ↦ spectralProjSingle ω (unitaryOfProjectiveMeasurement ω P i) (s i))
        (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_spectralProjSingle ω i j (s i) (s j)) =
      ∑ s' : I → ZMod d with ∀ i ∈ t, s' i = s i, P s' := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.noncommProd_empty]; simpa using hP.sum_univ_eq_one.symm
    | @insert k t hk ih =>
      rw [Finset.noncommProd_insert_of_notMem t k _ _ hk]
      have hcongr_t : t.noncommProd
          (fun i ↦ spectralProjSingle ω (unitaryOfProjectiveMeasurement ω P i) (s i)) _ =
        t.noncommProd (fun i ↦ spectralProjSingle ω (unitaryOfProjectiveMeasurement ω P i) (s i))
          (Set.pairwise_of_forall _ _ fun i j ↦
            hU.commute_spectralProjSingle ω i j (s i) (s j)) := rfl
      rw [hcongr_t, ih, spectralProjSingle_unitaryOfProjectiveMeasurement hω hP k (s k),
        Finset.sum_mul]
      have hmul_row (s₁ : I → ZMod d) :
          P s₁ * (∑ s₂ : I → ZMod d with ∀ i ∈ t, s₂ i = s i, P s₂) =
            if ∀ i ∈ t, s₁ i = s i then P s₁ else 0 := by
        rw [Finset.mul_sum]; split_ifs with ht₁
        · rw [Finset.sum_eq_single s₁ (fun _ _ hs₂ ↦ hP.mul_eq_zero_of_ne hs₂.symm)
            (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s₁, ht₁⟩) hnot)]
          exact (hP.isStarProjection s₁).isIdempotentElem.eq
        · exact Finset.sum_eq_zero fun s₂ hs₂ ↦
            hP.mul_eq_zero_of_ne fun heq ↦ ht₁ (heq ▸ (Finset.mem_filter.mp hs₂).2)
      simp_rw [hmul_row, ← Finset.sum_filter, Finset.filter_filter]
      congr 1; ext s'; simp [Finset.mem_insert]
  rw [hInd Finset.univ]
  have hfilter :
      (Finset.univ.filter fun s' : I → ZMod d ↦ ∀ i ∈ Finset.univ, s' i = s i) = {s} := by
    ext s'; simp [funext_iff]
  rw [hfilter, Finset.sum_singleton]

/-- **Joint Spectral Bijection for Commuting $d$-Torsion Unitaries**: given a primitive $d$-th root
of unity $\omega \in \mathbb{C}$, spectral synthesis and joint spectral decomposition establish a
bijection between commuting $d$-torsion unitary families and projective measurements. -/
noncomputable def commutingTorsionUnitaryEquiv {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    {U : I → (H →ₗ[ℂ] H) // IsCommutingTorsionUnitary d U} ≃
      {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H) // IsProjectiveMeasurement P} where
  toFun U := ⟨projectiveMeasurementOfUnitary ω U.val,
    isProjectiveMeasurement_projectiveMeasurementOfUnitary hω U.property⟩
  invFun P := ⟨unitaryOfProjectiveMeasurement ω P.val,
    isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω P.property⟩
  left_inv U :=
    Subtype.ext (unitaryOfProjectiveMeasurement_projectiveMeasurementOfUnitary hω U.property)
  right_inv P :=
    Subtype.ext (projectiveMeasurementOfUnitary_unitaryOfProjectiveMeasurement hω P.property)

/-- Unfolding identity for `commutingTorsionUnitaryEquiv`. -/
lemma commutingTorsionUnitaryEquiv_def {ω : ℂ} (hω : IsPrimitiveRoot ω d) :
    commutingTorsionUnitaryEquiv (H := H) (I := I) hω =
      { toFun := fun U ↦ ⟨projectiveMeasurementOfUnitary ω U.val,
          isProjectiveMeasurement_projectiveMeasurementOfUnitary hω U.property⟩
        invFun := fun P ↦ ⟨unitaryOfProjectiveMeasurement ω P.val,
          isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω P.property⟩
        left_inv := fun U ↦
          Subtype.ext (unitaryOfProjectiveMeasurement_projectiveMeasurementOfUnitary hω U.property)
        right_inv := fun P ↦
          Subtype.ext
            (projectiveMeasurementOfUnitary_unitaryOfProjectiveMeasurement hω P.property) } :=
  rfl

/-- Underlying finitely supported operator family of `commutingTorsionUnitaryEquiv hω U`. -/
@[simp, grind =] lemma commutingTorsionUnitaryEquiv_apply_coe {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    (U : {U : I → (H →ₗ[ℂ] H) // IsCommutingTorsionUnitary d U}) :
    (commutingTorsionUnitaryEquiv hω U : (I → ZMod d) →₀ (H →ₗ[ℂ] H)) =
      projectiveMeasurementOfUnitary ω U.val := rfl

/-- Underlying unitary operator family of `(commutingTorsionUnitaryEquiv hω).symm P`. -/
@[simp, grind =] lemma commutingTorsionUnitaryEquiv_symm_apply_coe {ω : ℂ}
    (hω : IsPrimitiveRoot ω d)
    (P : {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H) // IsProjectiveMeasurement P}) :
    ((commutingTorsionUnitaryEquiv hω).symm P : I → (H →ₗ[ℂ] H)) =
      unitaryOfProjectiveMeasurement ω P.val := rfl

end FiniteJointSpectral

section CommutingProduct

variable {I : Type*} [Fintype I]

/-- Commutative operator product $U^\alpha = \prod_{i \in I} U_i^{\alpha(e_i).\mathrm{val}}$
associated with a commuting $d$-torsion unitary family $U$ and additive homomorphism
$\alpha : (I \to \mathrm{ZMod}\,d) \to_+ \mathrm{ZMod}\,d$. -/
noncomputable def commutingTorsionUnitaryProd {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (α : (I → ZMod d) →+ ZMod d) : H →ₗ[ℂ] H := by
  classical
  exact Finset.univ.noncommProd
    (fun i : I ↦ U i ^ (α (Pi.single i 1)).val)
    (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_pow i j _ _)

/-- Unfolding identity for `commutingTorsionUnitaryProd` under classical decidability on $I$. -/
lemma commutingTorsionUnitaryProd_def {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (α : (I → ZMod d) →+ ZMod d) :
    commutingTorsionUnitaryProd hU α =
      (let _ : DecidableEq I := Classical.decEq I
       Finset.univ.noncommProd
         (fun i : I ↦ U i ^ (α (Pi.single i 1)).val)
         (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_pow i j _ _)) := rfl

/-- Expansion of `commutingTorsionUnitaryProd` as `Finset.noncommProd` under `[DecidableEq I]`. -/
lemma commutingTorsionUnitaryProd_eq_noncommProd [DecidableEq I] {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (α : (I → ZMod d) →+ ZMod d) :
    commutingTorsionUnitaryProd hU α =
      Finset.univ.noncommProd (fun i : I ↦ U i ^ (α (Pi.single i 1)).val)
        (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_pow i j _ _) := by
  rw [commutingTorsionUnitaryProd_def]
  refine Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _
  congr 3; ext j; by_cases hji : j = i <;> simp [hji]

/-- Congruence of `commutingTorsionUnitaryProd` across equal unitary families and homomorphisms. -/
lemma commutingTorsionUnitaryProd_congr {d : ℕ} {U₁ U₂ : I → (H →ₗ[ℂ] H)}
    (hU₁ : IsCommutingTorsionUnitary d U₁) (hU₂ : IsCommutingTorsionUnitary d U₂) (hU : U₁ = U₂)
    {α₁ α₂ : (I → ZMod d) →+ ZMod d} (hα : α₁ = α₂) :
    commutingTorsionUnitaryProd hU₁ α₁ = commutingTorsionUnitaryProd hU₂ α₂ := by subst hU hα; rfl

/-- Evaluating `commutingTorsionUnitaryProd` at the zero additive homomorphism yields $1$. -/
@[simp, grind =] lemma commutingTorsionUnitaryProd_zero {d : ℕ} {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) :
    commutingTorsionUnitaryProd hU (0 : (I → ZMod d) →+ ZMod d) = 1 := by
  classical
  rw [commutingTorsionUnitaryProd_eq_noncommProd]
  exact (Finset.noncommProd_eq_pow_card Finset.univ _ _ 1 (fun _ _ ↦ by simp)).trans (one_pow _)

variable {d : ℕ} [NeZero d]

/-- **Spectral Pushforward Identity for Commutative Operator Products**: for $U$ synthesized from a
projective measurement $P$ and $\alpha : (I \to \mathrm{ZMod}\,d) \to_+ \mathrm{ZMod}\,d$,
$U^\alpha = \sum_{a \in \mathrm{ZMod}\,d} \omega^{a.\mathrm{val}}\,(\alpha_* P)(a)$. -/
theorem commutingTorsionUnitaryProd_eq_sum_mapDomain {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P)
    (α : (I → ZMod d) →+ ZMod d) :
    commutingTorsionUnitaryProd
        (isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω hP) α =
      (P.mapDomain α).sum (fun a T ↦ (ω ^ a.val) • T) := by
  classical
  let hU := isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω hP
  have hfactor (i : I) : unitaryOfProjectiveMeasurement ω P i ^ (α (Pi.single i 1)).val =
      P.sum (fun s T ↦ ((ω ^ (s i).val) ^ (α (Pi.single i 1)).val) • T) := by
    rw [unitaryOfProjectiveMeasurement_apply, pow_finsupp_sum_smul_of_isProjectiveMeasurement hP]
  have hcomm_sum (i j : I) :
      Commute (P.sum (fun s T ↦ ((ω ^ (s i).val) ^ (α (Pi.single i 1)).val) • T))
        (P.sum (fun s T ↦ ((ω ^ (s j).val) ^ (α (Pi.single j 1)).val) • T)) := by
    rw [← hfactor i, ← hfactor j]; exact hU.commute_pow i j _ _
  have hcongr : Finset.univ.noncommProd
      (fun i : I ↦ unitaryOfProjectiveMeasurement ω P i ^ (α (Pi.single i 1)).val)
      (Set.pairwise_of_forall _ _ fun i j ↦ hU.commute_pow i j _ _) =
    Finset.univ.noncommProd
      (fun i : I ↦ P.sum (fun s T ↦ ((ω ^ (s i).val) ^ (α (Pi.single i 1)).val) • T))
      (Set.pairwise_of_forall _ _ hcomm_sum) := Finset.noncommProd_congr rfl (fun i _ ↦ hfactor i) _
  rw [commutingTorsionUnitaryProd_eq_noncommProd, hcongr,
    noncommProd_finsupp_sum_smul_of_isProjectiveMeasurement hP Finset.univ _ _,
    Finsupp.sum_mapDomain_index (fun _ ↦ smul_zero _) (fun _ _ _ ↦ smul_add _ _ _)]
  refine Finsupp.sum_congr fun s _ ↦ ?_
  congr 1; simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, ← TauCeti.pow_val_natCast hω.pow_eq_one]
  congr 2; rw [addMonoidHom_pi_eq_sum α s]; push_cast; simp only [ZMod.natCast_zmod_val]

/-- **Operator Equation vs. Pushed-Forward Projective Measurement Certainty**: for synthesized
$U = U(P)$, $U^\alpha = \omega^{c.\mathrm{val}} \cdot 1$ holds iff $(\alpha_* P)(c) = 1$. -/
theorem commutingTorsionUnitaryProd_eq_smul_one_iff {ω : ℂ} (hω : IsPrimitiveRoot ω d)
    {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P)
    (α : (I → ZMod d) →+ ZMod d) (c : ZMod d) :
    commutingTorsionUnitaryProd
        (isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω hP) α =
      (ω ^ c.val) • (1 : H →ₗ[ℂ] H) ↔ P.mapDomain α c = 1 := by
  rw [commutingTorsionUnitaryProd_eq_sum_mapDomain hω hP α]
  exact sum_root_smul_eq_smul_one_iff hω (hP.mapDomain α) c

/-- **Density-State Born Distribution Certainty Criterion**: if $\rho$ is a density operator on $H$
and $U^\alpha = \omega^{c.\mathrm{val}} \cdot 1$, then `bornFinsupp ρ (P.mapDomain α) =
Finsupp.single c 1`. -/
theorem bornFinsupp_mapDomain_eq_single_of_commutingTorsionUnitaryProd_eq {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H)} (hP : IsProjectiveMeasurement P)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (α : (I → ZMod d) →+ ZMod d) (c : ZMod d)
    (hEq : commutingTorsionUnitaryProd
      (isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω hP) α =
      (ω ^ c.val) • (1 : H →ₗ[ℂ] H)) :
    bornFinsupp ρ (P.mapDomain α) = Finsupp.single c 1 := by
  rw [eq_single_one_of_apply_eq_one (hP.mapDomain α)
      ((commutingTorsionUnitaryProd_eq_smul_one_iff hω hP α c).mp hEq),
    bornFinsupp_def, Finsupp.mapRange_single, bornTraceLinear_apply, mul_one, hρ.trace_eq_one,
    Complex.one_re]

private lemma prod_eq_synth {ω : ℂ} (hω : IsPrimitiveRoot ω d) {U : I → (H →ₗ[ℂ] H)}
    (hU : IsCommutingTorsionUnitary d U) (α : (I → ZMod d) →+ ZMod d) :
    commutingTorsionUnitaryProd hU α =
      commutingTorsionUnitaryProd (isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement hω
        (isProjectiveMeasurement_projectiveMeasurementOfUnitary hω hU)) α :=
  commutingTorsionUnitaryProd_congr hU _
    (unitaryOfProjectiveMeasurement_projectiveMeasurementOfUnitary hω hU).symm rfl

/-- **Spectral Decomposition of Commuting Product Operator**: for any commuting $d$-torsion unitary
family $U$, $U^\alpha = \sum_{a \in \mathrm{ZMod}\,d} \omega^{a.\mathrm{val}}\,
(\alpha_* \Pi_{\omega, U})(a)$. -/
theorem IsCommutingTorsionUnitary.commutingTorsionUnitaryProd_eq_sum_mapDomain {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U)
    (α : (I → ZMod d) →+ ZMod d) :
    commutingTorsionUnitaryProd hU α =
      ((projectiveMeasurementOfUnitary ω U).mapDomain α).sum (fun a T ↦ (ω ^ a.val) • T) := by
  rw [prod_eq_synth hω hU α]
  exact QuantumInformation.commutingTorsionUnitaryProd_eq_sum_mapDomain hω
    (isProjectiveMeasurement_projectiveMeasurementOfUnitary hω hU) α

/-- **Operator Equation vs. Joint Spectral Certainty**: for any commuting $d$-torsion unitary family
$U$, $U^\alpha = \omega^{c.\mathrm{val}} \cdot 1$ holds iff $(\alpha_* \Pi_{\omega, U})(c) = 1$. -/
theorem IsCommutingTorsionUnitary.commutingTorsionUnitaryProd_eq_smul_one_iff {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U)
    (α : (I → ZMod d) →+ ZMod d) (c : ZMod d) :
    commutingTorsionUnitaryProd hU α = (ω ^ c.val) • (1 : H →ₗ[ℂ] H) ↔
      (projectiveMeasurementOfUnitary ω U).mapDomain α c = 1 := by
  rw [prod_eq_synth hω hU α]
  exact QuantumInformation.commutingTorsionUnitaryProd_eq_smul_one_iff hω
    (isProjectiveMeasurement_projectiveMeasurementOfUnitary hω hU) α c

/-- **Born Certainty for Commuting Torsion Unitaries**: if $U$ is a commuting $d$-torsion unitary
family, $\rho$ is a density operator on $H$, and $U^\alpha = \omega^{c.\mathrm{val}} \cdot 1$, then
`bornFinsupp ρ ((projectiveMeasurementOfUnitary ω U).mapDomain α) = Finsupp.single c 1`. -/
theorem IsCommutingTorsionUnitary.bornFinsupp_mapDomain_eq_single {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (α : (I → ZMod d) →+ ZMod d) (c : ZMod d)
    (hEq : commutingTorsionUnitaryProd hU α = (ω ^ c.val) • (1 : H →ₗ[ℂ] H)) :
    bornFinsupp ρ ((projectiveMeasurementOfUnitary ω U).mapDomain α) = Finsupp.single c 1 := by
  refine bornFinsupp_mapDomain_eq_single_of_commutingTorsionUnitaryProd_eq hω
    (isProjectiveMeasurement_projectiveMeasurementOfUnitary hω hU) hρ α c ?_
  rwa [← prod_eq_synth hω hU α]

/-- **Born `PMF` Certainty for Commuting Torsion Unitaries**: if $U$ is a commuting $d$-torsion
unitary family, $\rho$ is a density operator on $H$, and
$U^\alpha = \omega^{c.\mathrm{val}} \cdot 1$, then the pushed-forward Born probability mass
function equals `PMF.pure c`. -/
theorem IsCommutingTorsionUnitary.bornPMF_mapDomain_eq_pure {ω : ℂ}
    (hω : IsPrimitiveRoot ω d) {U : I → (H →ₗ[ℂ] H)} (hU : IsCommutingTorsionUnitary d U)
    {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ) (α : (I → ZMod d) →+ ZMod d) (c : ZMod d)
    (hEq : commutingTorsionUnitaryProd hU α = (ω ^ c.val) • (1 : H →ₗ[ℂ] H)) :
    hρ.bornPMF ((isProjectiveMeasurement_projectiveMeasurementOfUnitary hω hU).mapDomain α) =
      PMF.pure c := by
  classical
  ext a
  rw [bornPMF_apply, show bornFinsupp ρ (Finsupp.mapDomain α (projectiveMeasurementOfUnitary ω U)) =
    Finsupp.single c 1 from hU.bornFinsupp_mapDomain_eq_single hω hρ α c hEq, PMF.pure_apply]
  by_cases hac : a = c <;> simp [hac]

end CommutingProduct

/-- Canonical specialization of `commutingTorsionUnitaryEquiv` ($d \ne 0$) to the standard
primitive $d$-th root of unity $\omega_d = \exp(2\pi i / d)$. -/
noncomputable def commutingTorsionUnitaryStdEquiv {I : Type*} [Fintype I] (d : ℕ) [NeZero d] :
    {U : I → (H →ₗ[ℂ] H) // IsCommutingTorsionUnitary d U} ≃
      {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H) // IsProjectiveMeasurement P} :=
  commutingTorsionUnitaryEquiv (isPrimitiveRoot_stdPrimitiveRoot d)

/-- Unfolding identity for `commutingTorsionUnitaryStdEquiv`. -/
lemma commutingTorsionUnitaryStdEquiv_def {I : Type*} [Fintype I] (d : ℕ) [NeZero d] :
    commutingTorsionUnitaryStdEquiv (H := H) (I := I) d =
      commutingTorsionUnitaryEquiv (isPrimitiveRoot_stdPrimitiveRoot d) := rfl

/-- Underlying finitely supported operator family of `commutingTorsionUnitaryStdEquiv d U`. -/
@[simp, grind =] lemma commutingTorsionUnitaryStdEquiv_apply_coe {I : Type*} [Fintype I] (d : ℕ)
    [NeZero d] (U : {U : I → (H →ₗ[ℂ] H) // IsCommutingTorsionUnitary d U}) :
    (commutingTorsionUnitaryStdEquiv d U : (I → ZMod d) →₀ (H →ₗ[ℂ] H)) =
      projectiveMeasurementOfUnitary (stdPrimitiveRoot d) U.val := rfl

/-- Underlying unitary operator family of `(commutingTorsionUnitaryStdEquiv d).symm P`. -/
@[simp, grind =] lemma commutingTorsionUnitaryStdEquiv_symm_apply_coe {I : Type*} [Fintype I]
    (d : ℕ) [NeZero d] (P : {P : (I → ZMod d) →₀ (H →ₗ[ℂ] H) // IsProjectiveMeasurement P}) :
    ((commutingTorsionUnitaryStdEquiv d).symm P : I → (H →ₗ[ℂ] H)) =
      unitaryOfProjectiveMeasurement (stdPrimitiveRoot d) P.val := rfl

end HilbertSpaceTheory

/-- Non-vacuity witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$ over
`Fin 2` with $d = 2$, there exists a commuting $2$-torsion unitary family. -/
theorem exists_isCommutingTorsionUnitary :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (_ : Nontrivial H) (I : Type) (_ : Fintype I) (_ : Nontrivial I)
      (U : I → (H →ₗ[ℂ] H)), IsCommutingTorsionUnitary 2 U := by
  let H := EuclideanSpace ℂ (Fin 2)
  let s₀ : Fin 2 → ZMod 2 := fun i ↦ if i = 0 then 1 else 0
  let P : (Fin 2 → ZMod 2) →₀ (H →ₗ[ℂ] H) := Finsupp.single s₀ 1
  exact ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    Fin 2, inferInstance, inferInstance, unitaryOfProjectiveMeasurement (-1) P,
    isCommutingTorsionUnitary_unitaryOfProjectiveMeasurement
      (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) (isProjectiveMeasurement_single_one s₀)⟩

/-- Non-tautology witness: on the nontrivial $2$-dimensional Hilbert space $\mathbb{C}^2$ over
`Fin 2`, there exists an operator family that is not a commuting $2$-torsion unitary family. -/
theorem exists_not_isCommutingTorsionUnitary :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (_ : Nontrivial H) (I : Type) (_ : Fintype I) (_ : Nontrivial I)
      (U : I → (H →ₗ[ℂ] H)), ¬ IsCommutingTorsionUnitary 2 U :=
  ⟨EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance, inferInstance,
    Fin 2, inferInstance, inferInstance, 0, not_isCommutingTorsionUnitary_zero 2⟩

end QuantumInformation
