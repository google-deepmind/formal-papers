module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# XXX Spin-1/2 Chain, Spin-Exchange Algebra, Symmetries, and Rational Yang--Baxter Equation

Operator-algebraic and integrable structure of the isotropic spin-$1/2$ Heisenberg (XXX) chain on
`QuantumInformation.QubitSpace N`: site swap operators (`bitSwap`, `siteSwapOp`), spin-$1/2$ ladder
and projection operators (`spinLoweringOp`, `spinRaisingOp`, `spinProjUpOp`, `spinProjDownOp`,
`pauliDotOp`), global $\mathrm{SU}(2)$ and $\mathbb{Z}_2$ symmetries (`totalSpinX`, `totalSpinY`,
`totalSpinZ`, `globalSpinFlipOp`), and the rational XXX $R$-matrix and Cayley $S$-matrix
(`xxxRPoly`, `xxxRMatrix`, `cayleyExchangeOp`) with exact Yang--Baxter characterization and real
unitarity.

## Main declarations

- `XXXSpinChain.bitSwap`, `XXXSpinChain.siteSwapOp`, `XXXSpinChain.siteSwapOp_mul_disjoint`,
  `XXXSpinChain.siteSwapOp_braid_left`, `XXXSpinChain.siteSwapOp_braid_right`,
  `XXXSpinChain.norm_siteSwapOp_le_one`.
- `XXXSpinChain.spinLoweringOp`, `XXXSpinChain.spinRaisingOp`, `XXXSpinChain.spinProjUpOp`,
  `XXXSpinChain.spinProjDownOp`, `XXXSpinChain.pauliDotOp`,
  `XXXSpinChain.pauliDotOp_eq_two_smul_siteSwapOp_sub_one`, `XXXSpinChain.pauliDotOp_eq_ladder`.
- `XXXSpinChain.totalSpinX`, `XXXSpinChain.totalSpinY`, `XXXSpinChain.totalSpinZ`,
  `XXXSpinChain.globalSpinFlipOp`, `XXXSpinChain.commute_pauliDotOp_totalSpinX`,
  `XXXSpinChain.commute_pauliDotOp_globalSpinFlipOp`.
- `XXXSpinChain.xxxRPoly`, `XXXSpinChain.xxxRMatrix`, `XXXSpinChain.xxxRPoly_yangBaxter`,
  `XXXSpinChain.xxxRMatrix_yangBaxter`, `XXXSpinChain.xxxRPoly_yangBaxter_iff`,
  `XXXSpinChain.cayleyExchangeOp`, `XXXSpinChain.cayleyExchangeOp_eq_xxxRMatrix`,
  `XXXSpinChain.norm_cayleyExchangeOp_real_apply`.

## Formalization notes

None.

## References

* Parameshwar R. Pasnoori, *Quantum Knizhnik-Zamolodchikov Equations and Integrability of
  Quantum Field Theories with Time-dependent Interaction Strength*, arXiv:2510.14764 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace XXXSpinChain

open QuantumInformation
open scoped BigOperators InnerProductSpace

section SiteSwap

/-- Coordinate bitstring transposition swapping the Boolean values at sites `i` and `j`. -/
def bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) : Fin N → Bool := fun k ↦ x (Equiv.swap i j k)

lemma bitSwap_def {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    bitSwap i j x = fun k ↦ x (Equiv.swap i j k) := by rfl

@[simp, grind =] lemma bitSwap_apply {N : ℕ} (i j : Fin N) (x : Fin N → Bool) (k : Fin N) :
    bitSwap i j x k = x (Equiv.swap i j k) := by rfl

@[simp] lemma bitSwap_self {N : ℕ} (i : Fin N) (x : Fin N → Bool) : bitSwap i i x = x := by
  ext k; simp

lemma bitSwap_comm_indices {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    bitSwap i j x = bitSwap j i x := by ext k; simp [Equiv.swap_comm]

@[simp, grind =] lemma bitSwap_bitSwap {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    bitSwap i j (bitSwap i j x) = x := by ext k; simp

/-- `bitSwap i j` is an involution on `Fin N → Bool`. -/
lemma bitSwap_involutive {N : ℕ} (i j : Fin N) : Function.Involutive (bitSwap i j) :=
  bitSwap_bitSwap i j

private lemma bitSwap_eq_iff {N : ℕ} (i j : Fin N) (y x : Fin N → Bool) :
    bitSwap i j y = x ↔ y = bitSwap i j x :=
  ⟨fun h ↦ h ▸ (bitSwap_bitSwap i j y).symm, fun h ↦ h ▸ bitSwap_bitSwap i j x⟩

private lemma bitSwap_of_eq {N : ℕ} {i j : Fin N} {x : Fin N → Bool} (h : x i = x j) :
    bitSwap i j x = x := by
  ext k; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

private lemma bitSwap_disjoint {N : ℕ} {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (x : Fin N → Bool) :
    bitSwap i j (bitSwap k l x) = bitSwap k l (bitSwap i j x) := by
  ext m; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all

/-- Two-site permutation (swap) operator $P_{ij}$ on `QubitSpace N`. -/
def siteSwapOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitSwap i j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (siteSwapOp i j ψ).ofLp x = ψ.ofLp (bitSwap i j x) := by rfl

/-- Swapping a site with itself yields the identity operator: $P_{ii} = I$. -/
@[simp] theorem siteSwapOp_self {N : ℕ} (i : Fin N) : siteSwapOp i i = 1 := by ext ψ x; simp

/-- Index symmetry of the site swap operator: $P_{ij} = P_{ji}$. -/
theorem siteSwapOp_comm_indices {N : ℕ} (i j : Fin N) : siteSwapOp i j = siteSwapOp j i := by
  ext ψ x; simp [bitSwap_comm_indices]

/-- Every site swap operator is an involution: $P_{ij}^2 = I$. -/
@[simp] theorem siteSwapOp_mul_self {N : ℕ} (i j : Fin N) :
    siteSwapOp i j * siteSwapOp i j = 1 := by ext ψ x; simp [Module.End.mul_eq_comp]

@[simp] theorem siteSwapOp_apply_siteSwapOp {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    siteSwapOp i j (siteSwapOp i j ψ) = ψ := DFunLike.congr_fun (siteSwapOp_mul_self i j) ψ

/-- Disjoint site swap operators commute: $P_{ij} P_{kl} = P_{kl} P_{ij}$. -/
theorem siteSwapOp_mul_disjoint {N : ℕ} {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    siteSwapOp i j * siteSwapOp k l = siteSwapOp k l * siteSwapOp i j := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, siteSwapOp_apply,
    bitSwap_disjoint hik hil hjk hjl]

/-- Left braid relations for distinct $i, j, k$: $P_{ik}P_{jk} = P_{ij}P_{ik} = P_{jk}P_{ij}$. -/
theorem siteSwapOp_braid_left {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    siteSwapOp i k * siteSwapOp j k = siteSwapOp i j * siteSwapOp i k ∧
      siteSwapOp i j * siteSwapOp i k = siteSwapOp j k * siteSwapOp i j := by
  constructor <;> ext ψ x <;>
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, siteSwapOp_apply] <;>
    exact congrArg ψ.ofLp (by ext m; simp only [bitSwap_apply, Equiv.swap_apply_def]; split_ifs <;>
      simp_all)

/-- Right braid relations for distinct $i, j, k$: $P_{ij}P_{jk} = P_{jk}P_{ik} = P_{ik}P_{ij}$. -/
theorem siteSwapOp_braid_right {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    siteSwapOp i j * siteSwapOp j k = siteSwapOp j k * siteSwapOp i k ∧
      siteSwapOp j k * siteSwapOp i k = siteSwapOp i k * siteSwapOp i j := by
  have ⟨h1, h2⟩ := siteSwapOp_braid_left hjk.symm hik.symm hij.symm
  simp only [siteSwapOp_comm_indices k i, siteSwapOp_comm_indices j i,
    siteSwapOp_comm_indices k j] at h1 h2
  exact ⟨h2.symm, h1.symm⟩

/-- Action of `siteSwapOp i j` on a basis ket: $P_{ij}|x\rangle = |\tau_{ij}(x)\rangle$. -/
@[simp] theorem siteSwapOp_ket {N : ℕ} (i j : Fin N) (x : Fin N → Bool) :
    siteSwapOp i j (ket x) = ket (bitSwap i j x) := by ext y; simp [ket_apply, bitSwap_eq_iff]

/-- Every site swap operator $P_{ij}$ is Hermitian (symmetric) on `QubitSpace N`. -/
theorem isSymmetric_siteSwapOp {N : ℕ} (i j : Fin N) : (siteSwapOp i j).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, siteSwapOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitSwap_involutive i j).toPerm (fun _ ↦ by simp) fun x _ ↦ by simp

@[simp] theorem norm_siteSwapOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    ‖siteSwapOp i j ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ← isSymmetric_siteSwapOp i j (siteSwapOp i j ψ) ψ,
    siteSwapOp_apply_siteSwapOp, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

/-- Operator norm bound for the site swap operator: $\|P_{ij}\| \le 1$. -/
theorem norm_siteSwapOp_le_one {N : ℕ} (i j : Fin N) :
    ‖LinearMap.toContinuousLinearMap (siteSwapOp i j)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    simp [LinearMap.coe_toContinuousLinearMap']

end SiteSwap

section SpinLadderAndDot

/-- Site-$i$ spin-lowering operator $S_-^{(i)}$ on `QubitSpace N` (`false = ↑`, `true = ↓`). -/
def spinLoweringOp {N : ℕ} (i : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ if x i then ψ.ofLp (bitFlip i x) else 0)
  map_add' _ _ := by ext x; by_cases hx : x i <;> simp [hx]
  map_smul' _ _ := by ext x; by_cases hx : x i <;> simp [hx]

@[simp, grind =] lemma spinLoweringOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) :
    (spinLoweringOp i ψ).ofLp x = if x i then ψ.ofLp (bitFlip i x) else 0 := by rfl

/-- Site-$i$ spin-raising operator $S_+^{(i)}$ on `QubitSpace N` (`false = ↑`, `true = ↓`). -/
def spinRaisingOp {N : ℕ} (i : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ if x i then 0 else ψ.ofLp (bitFlip i x))
  map_add' _ _ := by ext x; by_cases hx : x i <;> simp [hx]
  map_smul' _ _ := by ext x; by_cases hx : x i <;> simp [hx]

@[simp, grind =] lemma spinRaisingOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) :
    (spinRaisingOp i ψ).ofLp x = if x i then 0 else ψ.ofLp (bitFlip i x) := by rfl

/-- Site-$i$ spin-up orthogonal projector $P_\uparrow^{(i)}$ onto $\{x : x_i = \mathrm{false}\}$. -/
def spinProjUpOp {N : ℕ} (i : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ if x i then 0 else ψ.ofLp x)
  map_add' _ _ := by ext x; by_cases hx : x i <;> simp [hx]
  map_smul' _ _ := by ext x; by_cases hx : x i <;> simp [hx]

@[simp, grind =] lemma spinProjUpOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (spinProjUpOp i ψ).ofLp x = if x i then 0 else ψ.ofLp x := by rfl

/-- Site-$i$ spin-down projector $P_\downarrow^{(i)}$ onto $\{x : x_i = \mathrm{true}\}$. -/
def spinProjDownOp {N : ℕ} (i : Fin N) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ if x i then ψ.ofLp x else 0)
  map_add' _ _ := by ext x; by_cases hx : x i <;> simp [hx]
  map_smul' _ _ := by ext x; by_cases hx : x i <;> simp [hx]

@[simp, grind =] lemma spinProjDownOp_apply {N : ℕ} (i : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (spinProjDownOp i ψ).ofLp x = if x i then ψ.ofLp x else 0 := by rfl

/-- Pauli decomposition of the spin-lowering operator: $S_-^{(i)} = \frac{1}{2}(X_i - i Y_i)$. -/
theorem spinLoweringOp_eq_pauli {N : ℕ} (i : Fin N) :
    spinLoweringOp i = (1 / 2 : ℂ) • (pauliXOp i - Complex.I • pauliYOp i) := by
  ext ψ x; apply Complex.ext <;> cases hx : x i <;> simp [hx] <;> ring

/-- Pauli decomposition of the spin-raising operator: $S_+^{(i)} = \frac{1}{2}(X_i + i Y_i)$. -/
theorem spinRaisingOp_eq_pauli {N : ℕ} (i : Fin N) :
    spinRaisingOp i = (1 / 2 : ℂ) • (pauliXOp i + Complex.I • pauliYOp i) := by
  ext ψ x; apply Complex.ext <;> cases hx : x i <;> simp [hx] <;> ring

/-- Pauli decomposition of the spin-up projector: $P_\uparrow^{(i)} = \frac{1}{2}(I + Z_i)$. -/
theorem spinProjUpOp_eq_pauli {N : ℕ} (i : Fin N) :
    spinProjUpOp i = (1 / 2 : ℂ) • (1 + pauliZOp i) := by
  ext ψ x; cases hx : x i <;> simp [hx]; ring

/-- Pauli decomposition of the spin-down projector: $P_\downarrow^{(i)} = \frac{1}{2}(I - Z_i)$. -/
theorem spinProjDownOp_eq_pauli {N : ℕ} (i : Fin N) :
    spinProjDownOp i = (1 / 2 : ℂ) • (1 - pauliZOp i) := by
  ext ψ x; cases hx : x i <;> simp [hx]; ring

/-- Completeness of the site-$i$ spin projectors: $P_\uparrow^{(i)} + P_\downarrow^{(i)} = I$. -/
@[simp] theorem spinProjUpOp_add_spinProjDownOp {N : ℕ} (i : Fin N) :
    spinProjUpOp i + spinProjDownOp i = 1 := by ext ψ x; cases hx : x i <;> simp [hx]

/-- Ladder product identity: $S_+^{(i)} S_-^{(i)} = P_\uparrow^{(i)}$. -/
@[simp] theorem spinRaisingOp_mul_spinLoweringOp {N : ℕ} (i : Fin N) :
    spinRaisingOp i * spinLoweringOp i = spinProjUpOp i := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

/-- Ladder product identity: $S_-^{(i)} S_+^{(i)} = P_\downarrow^{(i)}$. -/
@[simp] theorem spinLoweringOp_mul_spinRaisingOp {N : ℕ} (i : Fin N) :
    spinLoweringOp i * spinRaisingOp i = spinProjDownOp i := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

@[simp] theorem spinLoweringOp_mul_self {N : ℕ} (i : Fin N) :
    spinLoweringOp i * spinLoweringOp i = 0 := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

@[simp] theorem spinRaisingOp_mul_self {N : ℕ} (i : Fin N) :
    spinRaisingOp i * spinRaisingOp i = 0 := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

@[simp] theorem spinProjUpOp_mul_self {N : ℕ} (i : Fin N) :
    spinProjUpOp i * spinProjUpOp i = spinProjUpOp i := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

@[simp] theorem spinProjDownOp_mul_self {N : ℕ} (i : Fin N) :
    spinProjDownOp i * spinProjDownOp i = spinProjDownOp i := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

@[simp] theorem spinProjUpOp_mul_spinProjDownOp {N : ℕ} (i : Fin N) :
    spinProjUpOp i * spinProjDownOp i = 0 := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

@[simp] theorem spinProjDownOp_mul_spinProjUpOp {N : ℕ} (i : Fin N) :
    spinProjDownOp i * spinProjUpOp i = 0 := by
  ext ψ x; cases hx : x i <;> simp [Module.End.mul_eq_comp, hx]

private lemma bitFlip_eq_iff {N : ℕ} (i : Fin N) (y x : Fin N → Bool) :
    bitFlip i y = x ↔ y = bitFlip i x :=
  ⟨fun h ↦ h ▸ (bitFlip_bitFlip i y).symm, fun h ↦ h ▸ bitFlip_bitFlip i x⟩

@[simp] theorem spinLoweringOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    spinLoweringOp i (ket x) = if x i then 0 else ket (Function.update x i true) := by
  ext y; cases hx : x i <;> by_cases hyi : y i = true
  · simp [hyi, bitFlip_eq_iff, show Function.update x i true = bitFlip i x by
      simp [bitFlip_apply, hx]]
  · have hne : y ≠ Function.update x i true := fun h ↦ by have := congrFun h i; simp [hyi] at this
    simp [hyi, hne]
  · have hne : bitFlip i y ≠ x := fun h ↦ by have := congrFun h i; simp [hx, hyi] at this
    simp [hyi, hne]
  · simp [hyi]

@[simp] theorem spinRaisingOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    spinRaisingOp i (ket x) = if x i then ket (Function.update x i false) else 0 := by
  ext y; cases hx : x i <;> by_cases hyi : y i = true
  · simp [hyi]
  · have hne : bitFlip i y ≠ x := fun h ↦ by have := congrFun h i; simp [hx, hyi] at this
    simp [hyi, hne]
  · have hne : y ≠ Function.update x i false := fun h ↦ by have := congrFun h i; simp [hyi] at this
    simp [hyi, hne]
  · simp [hyi, bitFlip_eq_iff, show Function.update x i false = bitFlip i x by
      simp [bitFlip_apply, hx]]

@[simp] theorem spinProjUpOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    spinProjUpOp i (ket x) = if x i then 0 else ket x := by
  ext y; cases hx : x i <;> by_cases hy : y = x <;> simp [hx, hy, ket_apply]

@[simp] theorem spinProjDownOp_ket {N : ℕ} (i : Fin N) (x : Fin N → Bool) :
    spinProjDownOp i (ket x) = if x i then ket x else 0 := by
  ext y; cases hx : x i <;> by_cases hy : y = x <;> simp [hx, hy, ket_apply]

/-- Spin-lowering operators at distinct sites commute. -/
theorem spinLoweringOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinLoweringOp i * spinLoweringOp j = spinLoweringOp j * spinLoweringOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinLoweringOp_apply,
    bitFlip_ne x hij.symm, bitFlip_ne x hij]; cases x i <;> cases x j <;> simp [bitFlip_comm i j x]

/-- Spin-raising operators at distinct sites commute. -/
theorem spinRaisingOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinRaisingOp i * spinRaisingOp j = spinRaisingOp j * spinRaisingOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinRaisingOp_apply,
    bitFlip_ne x hij.symm, bitFlip_ne x hij]; cases x i <;> cases x j <;> simp [bitFlip_comm i j x]

/-- Spin-lowering and spin-raising operators at distinct sites commute. -/
theorem spinLoweringOp_spinRaisingOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinLoweringOp i * spinRaisingOp j = spinRaisingOp j * spinLoweringOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinLoweringOp_apply,
    spinRaisingOp_apply, bitFlip_ne x hij.symm, bitFlip_ne x hij]
  cases x i <;> cases x j <;> simp [bitFlip_comm i j x]

/-- Spin-up projectors commute at all sites. -/
theorem spinProjUpOp_comm {N : ℕ} (i j : Fin N) :
    spinProjUpOp i * spinProjUpOp j = spinProjUpOp j * spinProjUpOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinProjUpOp_apply]
  cases x i <;> cases x j <;> simp

/-- Spin-down projectors commute at all sites. -/
theorem spinProjDownOp_comm {N : ℕ} (i j : Fin N) :
    spinProjDownOp i * spinProjDownOp j = spinProjDownOp j * spinProjDownOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinProjDownOp_apply]
  cases x i <;> cases x j <;> simp

/-- Spin-up and spin-down projectors commute at all sites. -/
theorem spinProjUpOp_spinProjDownOp_comm {N : ℕ} (i j : Fin N) :
    spinProjUpOp i * spinProjDownOp j = spinProjDownOp j * spinProjUpOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinProjUpOp_apply,
    spinProjDownOp_apply]; cases x i <;> cases x j <;> simp

/-- `spinLoweringOp i` commutes with `spinProjUpOp j` for $i \neq j$. -/
theorem spinLoweringOp_spinProjUpOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinLoweringOp i * spinProjUpOp j = spinProjUpOp j * spinLoweringOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinLoweringOp_apply,
    spinProjUpOp_apply, bitFlip_ne x hij.symm]; cases x i <;> cases x j <;> simp

/-- `spinLoweringOp i` commutes with `spinProjDownOp j` for $i \neq j$. -/
theorem spinLoweringOp_spinProjDownOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinLoweringOp i * spinProjDownOp j = spinProjDownOp j * spinLoweringOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinLoweringOp_apply,
    spinProjDownOp_apply, bitFlip_ne x hij.symm]; cases x i <;> cases x j <;> simp

/-- `spinRaisingOp i` commutes with `spinProjUpOp j` for $i \neq j$. -/
theorem spinRaisingOp_spinProjUpOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinRaisingOp i * spinProjUpOp j = spinProjUpOp j * spinRaisingOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinRaisingOp_apply,
    spinProjUpOp_apply, bitFlip_ne x hij.symm]; cases x i <;> cases x j <;> simp

/-- `spinRaisingOp i` commutes with `spinProjDownOp j` for $i \neq j$. -/
theorem spinRaisingOp_spinProjDownOp_comm_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    spinRaisingOp i * spinProjDownOp j = spinProjDownOp j * spinRaisingOp i := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, spinRaisingOp_apply,
    spinProjDownOp_apply, bitFlip_ne x hij.symm]; cases x i <;> cases x j <;> simp

private lemma norm_op_ite_le_one {N : ℕ} (T : Module.End ℂ (QubitSpace N))
    (P : (Fin N → Bool) → Prop) [DecidablePred P] (σ : Equiv.Perm (Fin N → Bool))
    (hT : ∀ ψ x, (T ψ).ofLp x = if P x then ψ.ofLp (σ x) else 0) :
    ‖LinearMap.toContinuousLinearMap T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  rw [one_mul, LinearMap.coe_toContinuousLinearMap']
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [EuclideanSpace.norm_sq_eq, hT]
  calc (∑ x : Fin N → Bool, ‖if P x then ψ.ofLp (σ x) else 0‖ ^ 2)
      ≤ ∑ x : Fin N → Bool, ‖ψ.ofLp (σ x)‖ ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ by by_cases hx : P x <;> simp [hx]
    _ = ∑ x : Fin N → Bool, ‖ψ.ofLp x‖ ^ 2 := Equiv.sum_comp σ (fun y ↦ ‖ψ.ofLp y‖ ^ 2)

/-- Operator norm bound for the spin-lowering operator: $\|S_-^{(i)}\| \le 1$. -/
theorem norm_spinLoweringOp_le_one {N : ℕ} (i : Fin N) :
    ‖LinearMap.toContinuousLinearMap (spinLoweringOp i)‖ ≤ 1 :=
  norm_op_ite_le_one _ (fun x ↦ x i = true) (bitFlipEquiv i) fun _ _ ↦ by simp

/-- Operator norm bound for the spin-raising operator: $\|S_+^{(i)}\| \le 1$. -/
theorem norm_spinRaisingOp_le_one {N : ℕ} (i : Fin N) :
    ‖LinearMap.toContinuousLinearMap (spinRaisingOp i)‖ ≤ 1 :=
  norm_op_ite_le_one _ (fun x ↦ ¬ x i = true) (bitFlipEquiv i) fun _ x ↦ by
    cases hx : x i <;> simp [hx]

/-- Operator norm bound for the spin-up projector: $\|P_\uparrow^{(i)}\| \le 1$. -/
theorem norm_spinProjUpOp_le_one {N : ℕ} (i : Fin N) :
    ‖LinearMap.toContinuousLinearMap (spinProjUpOp i)‖ ≤ 1 :=
  norm_op_ite_le_one _ (fun x ↦ ¬ x i = true) (Equiv.refl _) fun _ x ↦ by
    cases hx : x i <;> simp [hx]

/-- Operator norm bound for the spin-down projector: $\|P_\downarrow^{(i)}\| \le 1$. -/
theorem norm_spinProjDownOp_le_one {N : ℕ} (i : Fin N) :
    ‖LinearMap.toContinuousLinearMap (spinProjDownOp i)‖ ≤ 1 :=
  norm_op_ite_le_one _ (fun x ↦ x i = true) (Equiv.refl _) fun _ _ ↦ by simp

/-- Heisenberg Pauli dot product $\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j =
X_i X_j + Y_i Y_j + Z_i Z_j$. -/
noncomputable def pauliDotOp {N : ℕ} (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j

lemma pauliDotOp_def {N : ℕ} (i j : Fin N) : pauliDotOp i j =
    pauliXOp i * pauliXOp j + pauliYOp i * pauliYOp j + pauliZOp i * pauliZOp j := by rfl

@[simp, grind =] lemma pauliDotOp_apply {N : ℕ} (i j : Fin N) (ψ : QubitSpace N) :
    pauliDotOp i j ψ =
      pauliXOp i (pauliXOp j ψ) + pauliYOp i (pauliYOp j ψ) + pauliZOp i (pauliZOp j ψ) := by rfl

@[simp] theorem pauliDotOp_self {N : ℕ} (i : Fin N) : pauliDotOp i i = (3 : ℂ) • 1 := by
  rw [pauliDotOp_def, Module.End.mul_eq_comp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    pauliXOp_comp_self, pauliYOp_comp_self, pauliZOp_comp_self, ← Module.End.one_eq_id]
  ext ψ x; simp; ring

/-- Symmetry of `pauliDotOp`: $\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j =
\boldsymbol{\sigma}_j \cdot \boldsymbol{\sigma}_i$. -/
theorem pauliDotOp_comm_indices {N : ℕ} (i j : Fin N) : pauliDotOp i j = pauliDotOp j i := by
  simp only [pauliDotOp_def, Module.End.mul_eq_comp]
  rw [sub_eq_zero.mp (commutatorOp_pauliXOp i j), sub_eq_zero.mp (commutatorOp_pauliYOp i j),
    sub_eq_zero.mp (commutatorOp_pauliZOp i j)]

private lemma bitFlip_bitFlip_eq_bitSwap {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {x : Fin N → Bool} (hneq : x i ≠ x j) : bitFlip j (bitFlip i x) = bitSwap i j x := by
  ext m; by_cases hmi : m = i
  · rw [hmi]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
  · by_cases hmj : m = j
    · rw [hmj]; cases hxi : x i <;> cases hxj : x j <;> simp_all [bitFlip_apply, bitSwap_apply]
    · simp [bitFlip_apply, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hmi hmj, hmi, hmj]

/-- **Fundamental Heisenberg Exchange Identity**: for distinct sites $i \neq j$,
$\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j = 2 P_{ij} - I$. -/
theorem pauliDotOp_eq_two_smul_siteSwapOp_sub_one {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    pauliDotOp i j = (2 : ℂ) • siteSwapOp i j - 1 := by
  ext ψ x
  simp only [pauliDotOp_apply, LinearMap.sub_apply, LinearMap.smul_apply, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
    siteSwapOp_apply, Module.End.one_eq_id, LinearMap.id_apply, bitFlip_ne x hij.symm]
  by_cases h : x i = x j
  · rw [bitSwap_of_eq h, h]; apply Complex.ext <;> cases x j <;> simp <;> ring
  · rw [bitFlip_bitFlip_eq_bitSwap hij h]
    apply Complex.ext <;> cases hxi : x i <;> cases hxj : x j <;> simp_all <;> ring

/-- Ladder-operator expansion of the Heisenberg dot product for $i \neq j$:
$\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j =
2(S_+^{(i)} S_-^{(j)} + S_-^{(i)} S_+^{(j)}) + Z_i Z_j$. -/
theorem pauliDotOp_eq_ladder {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    pauliDotOp i j =
      (2 : ℂ) • (spinRaisingOp i * spinLoweringOp j + spinLoweringOp i * spinRaisingOp j) +
        pauliZOp i * pauliZOp j := by
  ext ψ x
  simp only [pauliDotOp_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pauliXOp_apply,
    pauliYOp_apply, pauliZOp_apply, spinRaisingOp_apply, spinLoweringOp_apply,
    bitFlip_ne x hij.symm]
  apply Complex.ext <;> cases x i <;> cases x j <;> simp <;> ring

end SpinLadderAndDot

section Symmetries

/-- Total spin-$x$ generator $S^x = \frac{1}{2}\sum_{i=0}^{N-1} X_i$ on `QubitSpace N`. -/
noncomputable def totalSpinX (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i

lemma totalSpinX_def (N : ℕ) : totalSpinX N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i := by rfl

@[simp, grind =] lemma totalSpinX_apply (N : ℕ) (ψ : QubitSpace N) :
    totalSpinX N ψ = (1 / 2 : ℂ) • ∑ i : Fin N, pauliXOp i ψ := by
  rw [totalSpinX_def, LinearMap.smul_apply, LinearMap.sum_apply]

/-- Total spin-$y$ generator $S^y = \frac{1}{2}\sum_{i=0}^{N-1} Y_i$ on `QubitSpace N`. -/
noncomputable def totalSpinY (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i

lemma totalSpinY_def (N : ℕ) : totalSpinY N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i := by rfl

@[simp, grind =] lemma totalSpinY_apply (N : ℕ) (ψ : QubitSpace N) :
    totalSpinY N ψ = (1 / 2 : ℂ) • ∑ i : Fin N, pauliYOp i ψ := by
  rw [totalSpinY_def, LinearMap.smul_apply, LinearMap.sum_apply]

/-- Total spin-$z$ generator $S^z = \frac{1}{2}\sum_{i=0}^{N-1} Z_i$ on `QubitSpace N`. -/
noncomputable def totalSpinZ (N : ℕ) : Module.End ℂ (QubitSpace N) :=
  (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i

lemma totalSpinZ_def (N : ℕ) : totalSpinZ N = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i := by rfl

@[simp, grind =] lemma totalSpinZ_apply (N : ℕ) (ψ : QubitSpace N) :
    totalSpinZ N ψ = (1 / 2 : ℂ) • ∑ i : Fin N, pauliZOp i ψ := by
  rw [totalSpinZ_def, LinearMap.smul_apply, LinearMap.sum_apply]

/-- Global $\mathbb{Z}_2$ spin-flip operator $\prod_{i=0}^{N-1} X_i$ on `QubitSpace N`. -/
def globalSpinFlipOp (N : ℕ) : Module.End ℂ (QubitSpace N) where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (fun k ↦ !x k))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] lemma globalSpinFlipOp_apply (N : ℕ) (ψ : QubitSpace N) (x : Fin N → Bool) :
    (globalSpinFlipOp N ψ).ofLp x = ψ.ofLp (fun k ↦ !x k) := by rfl

private lemma bitFlip_bitSwap_eq {N : ℕ} (i j k : Fin N) (x : Fin N → Bool) :
    bitFlip k (bitSwap i j x) = bitSwap i j (bitFlip (Equiv.swap i j k) x) := by
  ext m; by_cases hmk : m = k
  · subst hmk; simp [bitFlip_apply, bitSwap_apply]
  · simp [bitFlip_apply, bitSwap_apply, hmk, (Equiv.swap i j).injective.ne hmk]

/-- Conjugating $X_k$ by $P_{ij}$ permutes the site: $P_{ij} X_k = X_{\tau_{ij}(k)} P_{ij}$. -/
theorem siteSwapOp_mul_pauliXOp {N : ℕ} (i j k : Fin N) :
    siteSwapOp i j * pauliXOp k = pauliXOp (Equiv.swap i j k) * siteSwapOp i j := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, siteSwapOp_apply,
    pauliXOp_apply, bitFlip_bitSwap_eq]

/-- Conjugating $Y_k$ by $P_{ij}$ permutes the site: $P_{ij} Y_k = Y_{\tau_{ij}(k)} P_{ij}$. -/
theorem siteSwapOp_mul_pauliYOp {N : ℕ} (i j k : Fin N) :
    siteSwapOp i j * pauliYOp k = pauliYOp (Equiv.swap i j k) * siteSwapOp i j := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, siteSwapOp_apply,
    pauliYOp_apply, bitSwap_apply, bitFlip_bitSwap_eq]

/-- Conjugating $Z_k$ by $P_{ij}$ permutes the site: $P_{ij} Z_k = Z_{\tau_{ij}(k)} P_{ij}$. -/
theorem siteSwapOp_mul_pauliZOp {N : ℕ} (i j k : Fin N) :
    siteSwapOp i j * pauliZOp k = pauliZOp (Equiv.swap i j k) * siteSwapOp i j := by
  ext ψ x; simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, siteSwapOp_apply,
    pauliZOp_apply, bitSwap_apply]

private lemma commute_siteSwapOp_half_sum {N : ℕ} (i j : Fin N)
    (A : Fin N → Module.End ℂ (QubitSpace N))
    (hconj : ∀ k, siteSwapOp i j * A k = A (Equiv.swap i j k) * siteSwapOp i j) :
    Commute (siteSwapOp i j) ((1 / 2 : ℂ) • ∑ k : Fin N, A k) := by
  rw [commute_iff_eq, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1; rw [← Equiv.sum_comp (Equiv.swap i j) (fun k ↦ A k * siteSwapOp i j)]
  exact Finset.sum_congr rfl fun k _ ↦ hconj k

/-- Every site swap operator $P_{ij}$ commutes with $S^x$. -/
theorem commute_siteSwapOp_totalSpinX {N : ℕ} (i j : Fin N) :
    Commute (siteSwapOp i j) (totalSpinX N) :=
  commute_siteSwapOp_half_sum i j pauliXOp (siteSwapOp_mul_pauliXOp i j)

/-- Every site swap operator $P_{ij}$ commutes with $S^y$. -/
theorem commute_siteSwapOp_totalSpinY {N : ℕ} (i j : Fin N) :
    Commute (siteSwapOp i j) (totalSpinY N) :=
  commute_siteSwapOp_half_sum i j pauliYOp (siteSwapOp_mul_pauliYOp i j)

/-- Every site swap operator $P_{ij}$ commutes with $S^z$. -/
theorem commute_siteSwapOp_totalSpinZ {N : ℕ} (i j : Fin N) :
    Commute (siteSwapOp i j) (totalSpinZ N) :=
  commute_siteSwapOp_half_sum i j pauliZOp (siteSwapOp_mul_pauliZOp i j)

private lemma commute_pauliDotOp_of_commute_siteSwapOp {N : ℕ} {i j : Fin N}
    {T : Module.End ℂ (QubitSpace N)} (hcomm : Commute (siteSwapOp i j) T) :
    Commute (pauliDotOp i j) T := by
  by_cases hij : i = j
  · subst hij; rw [pauliDotOp_self]; exact (Commute.one_left T).smul_left (3 : ℂ)
  · rw [pauliDotOp_eq_two_smul_siteSwapOp_sub_one hij]
    exact (hcomm.smul_left (2 : ℂ)).sub_left (Commute.one_left T)

/-- Every `pauliDotOp i j` commutes with `totalSpinX N`. -/
theorem commute_pauliDotOp_totalSpinX {N : ℕ} (i j : Fin N) :
    Commute (pauliDotOp i j) (totalSpinX N) :=
  commute_pauliDotOp_of_commute_siteSwapOp (commute_siteSwapOp_totalSpinX i j)

/-- Every `pauliDotOp i j` commutes with `totalSpinY N`. -/
theorem commute_pauliDotOp_totalSpinY {N : ℕ} (i j : Fin N) :
    Commute (pauliDotOp i j) (totalSpinY N) :=
  commute_pauliDotOp_of_commute_siteSwapOp (commute_siteSwapOp_totalSpinY i j)

/-- Every `pauliDotOp i j` commutes with `totalSpinZ N`. -/
theorem commute_pauliDotOp_totalSpinZ {N : ℕ} (i j : Fin N) :
    Commute (pauliDotOp i j) (totalSpinZ N) :=
  commute_pauliDotOp_of_commute_siteSwapOp (commute_siteSwapOp_totalSpinZ i j)

private lemma commutatorOp_sum_pauli {N : ℕ} (A B C : Fin N → Module.End ℂ (QubitSpace N))
    (hsame : ∀ i, commutatorOp (A i) (B i) = ((2 : ℂ) * Complex.I) • C i)
    (hne : ∀ i j, i ≠ j → commutatorOp (A i) (B j) = 0) :
    commutatorOp ((1 / 2 : ℂ) • ∑ i : Fin N, A i) ((1 / 2 : ℂ) • ∑ j : Fin N, B j) =
      Complex.I • ((1 / 2 : ℂ) • ∑ i : Fin N, C i) := by
  apply LinearMap.ext; intro ψ
  have hsum : (∑ i : Fin N, ((∑ j : Fin N, A i (B j ψ)) - ∑ j : Fin N, B j (A i ψ))) =
      ∑ i : Fin N, ((2 : ℂ) * Complex.I) • C i ψ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simpa [commutatorOp_apply] using DFunLike.congr_fun (hsame i) ψ
    · intro j _ hji; simpa [commutatorOp_apply] using DFunLike.congr_fun (hne i j hji.symm) ψ
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp only [commutatorOp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← Finset.smul_sum]
  rw [← smul_sub, ← smul_sub, smul_smul, Finset.sum_comm (f := fun x d ↦ A d (B x ψ)),
    ← Finset.sum_sub_distrib, hsum, ← Finset.smul_sum, smul_smul, smul_smul]; congr 1; ring

/-- Global $\mathfrak{su}(2)$ Lie commutation relation $[S^x, S^y] = i S^z$. -/
theorem commutatorOp_totalSpinX_totalSpinY (N : ℕ) :
    commutatorOp (totalSpinX N) (totalSpinY N) = Complex.I • totalSpinZ N :=
  commutatorOp_sum_pauli pauliXOp pauliYOp pauliZOp commutatorOp_pauliXOp_pauliYOp_same
    fun _ _ hij ↦ commutatorOp_pauliXOp_pauliYOp_of_ne hij

/-- Global $\mathfrak{su}(2)$ Lie commutation relation $[S^y, S^z] = i S^x$. -/
theorem commutatorOp_totalSpinY_totalSpinZ (N : ℕ) :
    commutatorOp (totalSpinY N) (totalSpinZ N) = Complex.I • totalSpinX N :=
  commutatorOp_sum_pauli pauliYOp pauliZOp pauliXOp commutatorOp_pauliYOp_pauliZOp_same
    fun _ _ hij ↦ commutatorOp_pauliYOp_pauliZOp_of_ne hij

/-- Global $\mathfrak{su}(2)$ Lie commutation relation $[S^z, S^x] = i S^y$. -/
theorem commutatorOp_totalSpinZ_totalSpinX (N : ℕ) :
    commutatorOp (totalSpinZ N) (totalSpinX N) = Complex.I • totalSpinY N :=
  commutatorOp_sum_pauli pauliZOp pauliXOp pauliYOp commutatorOp_pauliZOp_pauliXOp_same
    fun _ _ hij ↦ commutatorOp_pauliZOp_pauliXOp_of_ne hij

/-- The global spin-flip operator is an involution: $\mathcal{F}^2 = I$. -/
@[simp] theorem globalSpinFlipOp_mul_self (N : ℕ) :
    globalSpinFlipOp N * globalSpinFlipOp N = 1 := by ext ψ x; simp [Module.End.mul_eq_comp]

@[simp] theorem globalSpinFlipOp_ket (N : ℕ) (x : Fin N → Bool) :
    globalSpinFlipOp N (ket x) = ket (fun k ↦ !x k) := by
  ext y; simp only [globalSpinFlipOp_apply, ket_apply]
  have heq : (fun k ↦ !y k) = x ↔ y = fun k ↦ !x k :=
    ⟨fun h ↦ by subst h; ext k; simp, fun h ↦ by subst h; ext k; simp⟩
  simp [heq]

/-- Every site swap operator $P_{ij}$ commutes with $\mathcal{F}$. -/
theorem commute_siteSwapOp_globalSpinFlipOp {N : ℕ} (i j : Fin N) :
    Commute (siteSwapOp i j) (globalSpinFlipOp N) := by
  rw [commute_iff_eq]; ext ψ x; simp [Module.End.mul_eq_comp, bitSwap_def]

/-- Every `pauliDotOp i j` commutes with `globalSpinFlipOp N`. -/
theorem commute_pauliDotOp_globalSpinFlipOp {N : ℕ} (i j : Fin N) :
    Commute (pauliDotOp i j) (globalSpinFlipOp N) :=
  commute_pauliDotOp_of_commute_siteSwapOp (commute_siteSwapOp_globalSpinFlipOp i j)

end Symmetries

section RationalRMatrix

/-- Polynomial rational Yang $R$-operator $\widetilde{R}_{ij}(u, c) = u I - c P_{ij}$. -/
def xxxRPoly {N : ℕ} (u c : ℂ) (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  u • (1 : Module.End ℂ (QubitSpace N)) - c • siteSwapOp i j

lemma xxxRPoly_def {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRPoly u c i j = u • (1 : Module.End ℂ (QubitSpace N)) - c • siteSwapOp i j := by rfl

@[simp, grind =] lemma xxxRPoly_apply {N : ℕ} (u c : ℂ) (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) :
    (xxxRPoly u c i j ψ).ofLp x = u * ψ.ofLp x - c * ψ.ofLp (bitSwap i j x) := by rfl

/-- Normalized rational XXX $R$-matrix $R_{ij}(u, c) = (u - c)^{-1}(u I - c P_{ij})$. -/
noncomputable def xxxRMatrix {N : ℕ} (u c : ℂ) (i j : Fin N) : Module.End ℂ (QubitSpace N) :=
  (u - c)⁻¹ • xxxRPoly u c i j

lemma xxxRMatrix_def {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRMatrix u c i j = (u - c)⁻¹ • xxxRPoly u c i j := by rfl

@[simp, grind =] lemma xxxRMatrix_apply {N : ℕ} (u c : ℂ) (i j : Fin N) (ψ : QubitSpace N)
    (x : Fin N → Bool) : (xxxRMatrix u c i j ψ).ofLp x =
      (u - c)⁻¹ * (u * ψ.ofLp x - c * ψ.ofLp (bitSwap i j x)) := by rfl

private lemma siteSwap_linear_mul {N : ℕ} (i j : Fin N) (a₁ b₁ a₂ b₂ : ℂ) :
    (a₁ • (1 : Module.End ℂ (QubitSpace N)) + b₁ • siteSwapOp i j) *
      (a₂ • (1 : Module.End ℂ (QubitSpace N)) + b₂ • siteSwapOp i j) =
      (a₁ * a₂ + b₁ * b₂) • 1 + (a₁ * b₂ + b₁ * a₂) • siteSwapOp i j := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    siteSwapOp_mul_self]; module

/-- Index symmetry of `xxxRPoly`: $\widetilde{R}_{ij}(u, c) = \widetilde{R}_{ji}(u, c)$. -/
theorem xxxRPoly_comm_indices {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRPoly u c i j = xxxRPoly u c j i := by simp only [xxxRPoly_def, siteSwapOp_comm_indices]

/-- Index symmetry of `xxxRMatrix`: $R_{ij}(u, c) = R_{ji}(u, c)$. -/
theorem xxxRMatrix_comm_indices {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRMatrix u c i j = xxxRMatrix u c j i := by simp only [xxxRMatrix_def, xxxRPoly_comm_indices]

@[simp] theorem xxxRPoly_zero {N : ℕ} (c : ℂ) (i j : Fin N) :
    xxxRPoly 0 c i j = -c • siteSwapOp i j := by rw [xxxRPoly_def, zero_smul, zero_sub, neg_smul]

/-- Initial condition at $u = 0$: for $c \neq 0$, $R_{ij}(0, c) = P_{ij}$. -/
theorem xxxRMatrix_zero {N : ℕ} {c : ℂ} (hc : c ≠ 0) (i j : Fin N) :
    xxxRMatrix 0 c i j = siteSwapOp i j := by
  rw [xxxRMatrix_def, xxxRPoly_zero, zero_sub, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hc),
    one_smul]

/-- Polynomial unitarity: $\widetilde{R}_{ij}(u, c)\,\widetilde{R}_{ij}(-u, c) = (c^2 - u^2)I$. -/
theorem xxxRPoly_mul_neg {N : ℕ} (u c : ℂ) (i j : Fin N) :
    xxxRPoly u c i j * xxxRPoly (-u) c i j = (c ^ 2 - u ^ 2) • 1 := by
  simp only [xxxRPoly_def, sub_eq_add_neg, ← neg_smul]; rw [siteSwap_linear_mul]; ring_nf; simp

/-- Normalized unitarity away from the poles $u \neq \pm c$: $R_{ij}(u, c)\,R_{ij}(-u, c) = I$. -/
theorem xxxRMatrix_mul_neg {N : ℕ} {u c : ℂ} (huc : u ≠ c) (hunc : u ≠ -c) (i j : Fin N) :
    xxxRMatrix u c i j * xxxRMatrix (-u) c i j = 1 := by
  rw [xxxRMatrix_def, xxxRMatrix_def, smul_mul_assoc, mul_smul_comm, xxxRPoly_mul_neg, smul_smul,
    smul_smul]
  have h1 : u - c ≠ 0 := sub_ne_zero.mpr huc
  have h2 : -u - c ≠ 0 := fun h ↦ hunc (by linear_combination -h)
  rw [show (u - c)⁻¹ * (-u - c)⁻¹ * (c ^ 2 - u ^ 2) = 1 by field_simp [h1, h2]; ring, one_smul]

/-- Polynomial $R$-matrices on disjoint site pairs commute. -/
theorem xxxRPoly_disjoint_comm {N : ℕ} (u v c₁ c₂ : ℂ) {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    xxxRPoly u c₁ i j * xxxRPoly v c₂ k l = xxxRPoly v c₂ k l * xxxRPoly u c₁ i j := by
  simp only [xxxRPoly_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    siteSwapOp_mul_disjoint hik hil hjk hjl]
  ext ψ x; simp only [LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    Module.End.one_eq_id, LinearMap.id_apply, smul_eq_mul]; ring

/-- Normalized rational $R$-matrices on disjoint site pairs commute. -/
theorem xxxRMatrix_disjoint_comm {N : ℕ} (u v c₁ c₂ : ℂ) {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    xxxRMatrix u c₁ i j * xxxRMatrix v c₂ k l = xxxRMatrix v c₂ k l * xxxRMatrix u c₁ i j := by
  rw [xxxRMatrix_def, xxxRMatrix_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    xxxRPoly_disjoint_comm u v c₁ c₂ hik hil hjk hjl, smul_comm]

/-- Operator norm bound for `xxxRPoly`: $\|\widetilde{R}_{ij}(u, c)\| \le \|u\| + \|c\|$. -/
theorem norm_xxxRPoly_le {N : ℕ} (u c : ℂ) (i j : Fin N) :
    ‖LinearMap.toContinuousLinearMap (xxxRPoly u c i j)‖ ≤ ‖u‖ + ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap']
  calc ‖u • ψ - c • siteSwapOp i j ψ‖ ≤ ‖u • ψ‖ + ‖c • siteSwapOp i j ψ‖ := norm_sub_le _ _
    _ = (‖u‖ + ‖c‖) * ‖ψ‖ := by rw [norm_smul, norm_smul, norm_siteSwapOp_apply]; ring

/-- Operator norm bound for `xxxRMatrix`: $\|R_{ij}(u, c)\| \le (\|u\| + \|c\|) / \|u - c\|$. -/
theorem norm_xxxRMatrix_le {N : ℕ} (u c : ℂ) (i j : Fin N) :
    ‖LinearMap.toContinuousLinearMap (xxxRMatrix u c i j)‖ ≤ (‖u‖ + ‖c‖) / ‖u - c‖ := by
  rw [xxxRMatrix_def, map_smul, div_eq_mul_inv, mul_comm, ← norm_inv]
  exact (ContinuousLinearMap.opNorm_smul_le _ _).trans (by gcongr; exact norm_xxxRPoly_le u c i j)

/-- Action of `xxxRPoly u c i j` on a symmetric basis ket with $x_i = x_j$. -/
theorem xxxRPoly_apply_ket_same {N : ℕ} (u c : ℂ) {i j : Fin N} {x : Fin N → Bool}
    (hx : x i = x j) : xxxRPoly u c i j (ket x) = (u - c) • ket x := by
  rw [xxxRPoly_def, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    Module.End.one_eq_id, LinearMap.id_apply, siteSwapOp_ket, bitSwap_of_eq hx, sub_smul]

/-- Action of `xxxRMatrix u c i j` on a symmetric basis ket ($u \neq c$, $x_i = x_j$). -/
theorem xxxRMatrix_apply_ket_same {N : ℕ} {u c : ℂ} (huc : u ≠ c) {i j : Fin N}
    {x : Fin N → Bool} (hx : x i = x j) : xxxRMatrix u c i j (ket x) = ket x := by
  rw [xxxRMatrix_def, LinearMap.smul_apply, xxxRPoly_apply_ket_same u c hx, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr huc), one_smul]

/-- Exact Yang--Baxter defect formula for three polynomial XXX $R$-matrices on distinct sites. -/
theorem xxxRPoly_yangBaxter_diff {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v w c : ℂ) :
    xxxRPoly u c i j * xxxRPoly v c i k * xxxRPoly w c j k -
      xxxRPoly w c j k * xxxRPoly v c i k * xxxRPoly u c i j =
      (c ^ 2 * (u + w - v)) •
        (siteSwapOp i j * siteSwapOp i k - siteSwapOp i k * siteSwapOp i j) := by
  have hbl := siteSwapOp_braid_left hij hik hjk; have hbr := siteSwapOp_braid_right hij hik hjk
  have h3L : siteSwapOp i j * siteSwapOp i k * siteSwapOp j k = siteSwapOp i k := by
    rw [mul_assoc, hbl.1, ← mul_assoc, siteSwapOp_mul_self, one_mul]
  simp only [xxxRPoly_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    hbl.1, hbl.2.symm, hbr.1.trans hbr.2, hbr.2, h3L, mul_assoc, siteSwapOp_mul_self]
  ext ψ x; simp only [LinearMap.sub_apply, LinearMap.smul_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]; ring

/-- Polynomial Yang--Baxter equation for distinct sites $i, j, k$. -/
theorem xxxRPoly_yangBaxter {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℂ) :
    xxxRPoly a c i j * xxxRPoly b c i k * xxxRPoly (b - a) c j k =
      xxxRPoly (b - a) c j k * xxxRPoly b c i k * xxxRPoly a c i j := by
  rw [← sub_eq_zero, xxxRPoly_yangBaxter_diff hij hik hjk,
    show c ^ 2 * (a + (b - a) - b) = 0 by ring, zero_smul]

/-- Rational Yang--Baxter equation for `xxxRMatrix` on distinct sites $i, j, k$. -/
theorem xxxRMatrix_yangBaxter {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℂ) :
    xxxRMatrix a c i j * xxxRMatrix b c i k * xxxRMatrix (b - a) c j k =
      xxxRMatrix (b - a) c j k * xxxRMatrix b c i k * xxxRMatrix a c i j := by
  simp only [xxxRMatrix_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [xxxRPoly_yangBaxter hij hik hjk a b c]; ring_nf

/-- Exact algebraic characterization of the Yang--Baxter equation for `xxxRPoly`:
$\widetilde{R}_{ij}(u)\widetilde{R}_{ik}(v)\widetilde{R}_{jk}(w) =
\widetilde{R}_{jk}(w)\widetilde{R}_{ik}(v)\widetilde{R}_{ij}(u) \iff c^2(u + w - v) = 0$. -/
theorem xxxRPoly_yangBaxter_iff {N : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v w c : ℂ) :
    xxxRPoly u c i j * xxxRPoly v c i k * xxxRPoly w c j k =
      xxxRPoly w c j k * xxxRPoly v c i k * xxxRPoly u c i j ↔ c ^ 2 * (u + w - v) = 0 := by
  refine ⟨fun h ↦ ?_, fun hc ↦ by
    rw [← sub_eq_zero, xxxRPoly_yangBaxter_diff hij hik hjk, hc, zero_smul]⟩
  have hdiff := xxxRPoly_yangBaxter_diff hij hik hjk u v w c
  rw [sub_eq_zero.mpr h] at hdiff
  let x₀ : Fin N → Bool := fun m ↦ decide (m = i)
  let y₁ : Fin N → Bool := bitSwap i j (bitSwap i k x₀)
  have hne : y₁ ≠ bitSwap i k (bitSwap i j x₀) := fun heq ↦ by
    have hk := congrFun heq k
    simp [y₁, x₀, bitSwap_apply, Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm, hij.symm] at hk
  have hpt := congrArg (fun T : Module.End ℂ (QubitSpace N) ↦ (T (ket x₀)).ofLp y₁) hdiff
  simpa [Module.End.mul_eq_comp, y₁, ket_apply, hne] using hpt.symm

/-- Cayley spin-exchange $S$-matrix
$S_{ij}(g) = (2I - ig\,\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j)
(2I + ig\,\boldsymbol{\sigma}_i \cdot \boldsymbol{\sigma}_j)^{-1}$. -/
noncomputable def cayleyExchangeOp {N : ℕ} (g : ℂ) (i j : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) - (Complex.I * g) • pauliDotOp i j) *
    Ring.inverse
      ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * g) • pauliDotOp i j)

lemma cayleyExchangeOp_def {N : ℕ} (g : ℂ) (i j : Fin N) :
    cayleyExchangeOp g i j =
      ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) - (Complex.I * g) • pauliDotOp i j) *
        Ring.inverse
          ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * g) • pauliDotOp i j) := by
  rfl

private lemma siteSwap_conj_linear_mul {N : ℕ} (i j : Fin N) (α β : ℂ) :
    (α • (1 : Module.End ℂ (QubitSpace N)) + β • siteSwapOp i j) *
      (α • 1 - β • siteSwapOp i j) = (α ^ 2 - β ^ 2) • 1 ∧
    (α • (1 : Module.End ℂ (QubitSpace N)) - β • siteSwapOp i j) *
      (α • 1 + β • siteSwapOp i j) = (α ^ 2 - β ^ 2) • 1 := by
  constructor <;> · simp only [sub_eq_add_neg, ← neg_smul, siteSwap_linear_mul]; ring_nf; simp

private lemma two_add_I_mul_pauliDotOp_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) (g : ℂ) :
    (2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * g) • pauliDotOp i j =
      (2 - Complex.I * g) • 1 + (2 * Complex.I * g) • siteSwapOp i j := by
  rw [pauliDotOp_eq_two_smul_siteSwapOp_sub_one hij]; ext ψ x; simp; ring

private lemma two_sub_I_mul_pauliDotOp_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) (g : ℂ) :
    (2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) - (Complex.I * g) • pauliDotOp i j =
      (2 + Complex.I * g) • 1 + (-2 * Complex.I * g) • siteSwapOp i j := by
  rw [pauliDotOp_eq_two_smul_siteSwapOp_sub_one hij]; ext ψ x; simp; ring

private lemma cayley_denom_inverses {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : ℂ}
    (hg1 : 2 + Complex.I * g ≠ 0) (hg2 : 2 - 3 * Complex.I * g ≠ 0) :
    let A := (2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * g) • pauliDotOp i j
    let B := ((2 + Complex.I * g) * (2 - 3 * Complex.I * g))⁻¹ •
      ((2 - Complex.I * g) • (1 : Module.End ℂ (QubitSpace N)) -
        (2 * Complex.I * g) • siteSwapOp i j)
    A * B = 1 ∧ B * A = 1 := by
  intro A B
  have hsq : (2 - Complex.I * g) ^ 2 - (2 * Complex.I * g) ^ 2 =
      (2 + Complex.I * g) * (2 - 3 * Complex.I * g) := by apply Complex.ext <;> simp [sq] <;> ring
  have ⟨h1, h2⟩ := siteSwap_conj_linear_mul i j (2 - Complex.I * g) (2 * Complex.I * g)
  dsimp [A, B]; rw [two_add_I_mul_pauliDotOp_eq hij g, mul_smul_comm, smul_mul_assoc, h1, h2, hsq,
    smul_smul, inv_mul_cancel₀ (mul_ne_zero hg1 hg2), one_smul]
  exact ⟨rfl, rfl⟩

/-- Invertibility of `2 • 1 + (I * g) • pauliDotOp i j` away from poles. -/
theorem isUnit_two_add_mul_pauliDotOp {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : ℂ}
    (hg1 : 2 + Complex.I * g ≠ 0) (hg2 : 2 - 3 * Complex.I * g ≠ 0) :
    IsUnit ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * g) • pauliDotOp i j) :=
  let ⟨hAB, hBA⟩ := cayley_denom_inverses hij hg1 hg2; ⟨⟨_, _, hAB, hBA⟩, rfl⟩

/-- Explicit inverse of `2 • 1 + (I * g) • pauliDotOp i j` away from poles. -/
theorem ringInverse_two_add_mul_pauliDotOp {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : ℂ}
    (hg1 : 2 + Complex.I * g ≠ 0) (hg2 : 2 - 3 * Complex.I * g ≠ 0) :
    Ring.inverse
        ((2 : ℂ) • (1 : Module.End ℂ (QubitSpace N)) + (Complex.I * g) • pauliDotOp i j) =
      ((2 + Complex.I * g) * (2 - 3 * Complex.I * g))⁻¹ •
        ((2 - Complex.I * g) • (1 : Module.End ℂ (QubitSpace N)) -
          (2 * Complex.I * g) • siteSwapOp i j) := by
  have ⟨hAB, _⟩ := cayley_denom_inverses hij hg1 hg2
  calc Ring.inverse _ = Ring.inverse _ * (_ * _) := by rw [hAB, mul_one]
    _ = _ := Ring.inverse_mul_cancel_left _ _ (isUnit_two_add_mul_pauliDotOp hij hg1 hg2)

/-- Explicit swap-operator expansion of `cayleyExchangeOp g i j` for $i \neq j$. -/
theorem cayleyExchangeOp_eq_smul_siteSwapOp {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : ℂ}
    (hg1 : 2 + Complex.I * g ≠ 0) (hg2 : 2 - 3 * Complex.I * g ≠ 0) :
    cayleyExchangeOp g i j =
      ((2 + Complex.I * g) * (2 - 3 * Complex.I * g))⁻¹ •
        ((4 - 3 * g ^ 2) • (1 : Module.End ℂ (QubitSpace N)) -
          (8 * Complex.I * g) • siteSwapOp i j) := by
  rw [cayleyExchangeOp_def, two_sub_I_mul_pauliDotOp_eq hij g,
    ringInverse_two_add_mul_pauliDotOp hij hg1 hg2,
    show (2 - Complex.I * g) • (1 : Module.End ℂ (QubitSpace N)) -
      (2 * Complex.I * g) • siteSwapOp i j =
      (2 - Complex.I * g) • 1 + (-2 * Complex.I * g) • siteSwapOp i j by
      rw [sub_eq_add_neg, ← neg_smul, neg_mul, neg_mul],
    mul_smul_comm, siteSwap_linear_mul]
  congr 1; ext ψ x; apply Complex.ext <;> simp [sq] <;> ring

/-- **Cayley / Spin-Exchange Rational $S$-Matrix Identity**: for $i \neq j$ and $g \in \mathbb{C}$
away from poles, setting $f(g) = (1 - \frac{3}{4}g^2)/(2g)$ yields
$S_{ij}(g) = \frac{2 - ig}{2 + ig} R_{ij}(i f(g), -1)$. -/
theorem cayleyExchangeOp_eq_xxxRMatrix {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : ℂ}
    (hg0 : g ≠ 0) (hg1 : 2 + Complex.I * g ≠ 0) (hg2 : 2 - 3 * Complex.I * g ≠ 0)
    (hg3 : 2 - Complex.I * g ≠ 0) :
    cayleyExchangeOp g i j =
      ((2 - Complex.I * g) / (2 + Complex.I * g)) •
        xxxRMatrix (Complex.I * ((1 - 3 * g ^ 2 / 4) / (2 * g))) (-1) i j := by
  rw [cayleyExchangeOp_eq_smul_siteSwapOp hij hg1 hg2, xxxRMatrix_def, xxxRPoly_def, smul_smul]
  have h1 : (Complex.I * ((1 - 3 * g ^ 2 / 4) / (2 * g)) - -1) * (-8 * Complex.I * g) =
      (2 - 3 * Complex.I * g) * (2 - Complex.I * g) := by
    field_simp [hg0]; apply Complex.ext <;> simp [sq] <;> ring
  have hinv : (Complex.I * ((1 - 3 * g ^ 2 / 4) / (2 * g)) - -1)⁻¹ =
      (-8 * Complex.I * g) / ((2 - 3 * Complex.I * g) * (2 - Complex.I * g)) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [mul_div_assoc', h1, div_self (mul_ne_zero hg2 hg3)]
  rw [hinv, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1 <;> congr 1
  · field_simp [hg0, hg1, hg2, hg3]; rw [Complex.I_sq]; ring
  · field_simp [hg1, hg2, hg3]

/-- Direct site-swap presentation of the Cayley $S$-matrix identity. -/
theorem cayleyExchangeOp_eq_siteSwapOp {N : ℕ} {i j : Fin N} (hij : i ≠ j) {g : ℂ}
    (hg0 : g ≠ 0) (hg1 : 2 + Complex.I * g ≠ 0) (hg2 : 2 - 3 * Complex.I * g ≠ 0)
    (hg3 : 2 - Complex.I * g ≠ 0) :
    let f : ℂ := (1 - 3 * g ^ 2 / 4) / (2 * g)
    cayleyExchangeOp g i j =
      ((2 - Complex.I * g) / (2 + Complex.I * g)) •
        ((Complex.I * f + 1)⁻¹ • ((Complex.I * f) • 1 + siteSwapOp i j)) := by
  intro f
  rw [cayleyExchangeOp_eq_xxxRMatrix hij hg0 hg1 hg2 hg3, xxxRMatrix_def, xxxRPoly_def]
  simp [sub_neg_eq_add, neg_smul]; congr 1

private lemma norm_sq_real_sub_I_real_siteSwap {N : ℕ} (i j : Fin N) (a b : ℝ)
    (ψ : QubitSpace N) :
    ‖(a : ℂ) • ψ - (Complex.I * (b : ℂ)) • siteSwapOp i j ψ‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖ψ‖ ^ 2 := by
  have him : (⟪ψ, siteSwapOp i j ψ⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp (by rw [inner_conj_symm, isSymmetric_siteSwapOp i j ψ ψ])
  have hre : RCLike.re ⟪(a : ℂ) • ψ, (Complex.I * (b : ℂ)) • siteSwapOp i j ψ⟫_ℂ = 0 := by
    rw [RCLike.re_eq_complex_re, inner_smul_left, inner_smul_right]
    simp [Complex.conj_ofReal, Complex.mul_re, him]
  rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, norm_siteSwapOp_apply, hre]
  simp only [mul_zero, sub_zero, mul_pow, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring

/-- Unitarity of the Cayley spin-exchange operator $S_{ij}(r)$ for every real coupling
$r \in \mathbb{R}$ and distinct sites $i \neq j$. -/
theorem norm_cayleyExchangeOp_real_apply {N : ℕ} {i j : Fin N} (hij : i ≠ j) (r : ℝ)
    (ψ : QubitSpace N) : ‖cayleyExchangeOp (r : ℂ) i j ψ‖ = ‖ψ‖ := by
  have hg1 : 2 + Complex.I * (r : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hg2 : 2 - 3 * Complex.I * (r : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  rw [cayleyExchangeOp_eq_smul_siteSwapOp hij hg1 hg2]
  have hsq : ‖((4 - 3 * (r : ℂ) ^ 2) • (1 : Module.End ℂ (QubitSpace N)) -
      (8 * Complex.I * (r : ℂ)) • siteSwapOp i j) ψ‖ ^ 2 =
      ((4 - 3 * r ^ 2) ^ 2 + (8 * r) ^ 2) * ‖ψ‖ ^ 2 := by
    have h := norm_sq_real_sub_I_real_siteSwap i j (4 - 3 * r ^ 2) (8 * r) ψ
    have hα : ((4 - 3 * r ^ 2 : ℝ) : ℂ) = 4 - 3 * (r : ℂ) ^ 2 := by push_cast; ring
    have hβ : Complex.I * ((8 * r : ℝ) : ℂ) = 8 * Complex.I * (r : ℂ) := by push_cast; ring
    rw [hα, hβ] at h
    simpa [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply]
      using h
  have hden : ‖(2 + Complex.I * (r : ℂ)) * (2 - 3 * Complex.I * (r : ℂ))‖ ^ 2 =
      (4 - 3 * r ^ 2) ^ 2 + (8 * r) ^ 2 := by
    rw [norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply]; simp; ring
  have hpos : 0 < (4 - 3 * r ^ 2) ^ 2 + (8 * r) ^ 2 := by
    rw [show (4 - 3 * r ^ 2) ^ 2 + (8 * r) ^ 2 = (4 + r ^ 2) * (4 + 9 * r ^ 2) by ring]; positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [LinearMap.smul_apply, norm_smul, mul_pow, norm_inv, inv_pow, hsq, hden, ← mul_assoc,
    inv_mul_cancel₀ hpos.ne', one_mul]

end RationalRMatrix

end XXXSpinChain

end
