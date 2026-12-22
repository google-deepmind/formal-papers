module

public import PaperLib.LinearAlgebra.QuantumInformation.CliffordStabilizer
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.ENat.Basic

/-!
# Subgroup-Relative Gate Synthesis Counts, Unitary $T$-Count, and Partial Trace

This module develops general `(H, W)`-gate synthesis counts in groups, the Clifford+$T$ unitary
$T$-count `tCount` on `n`-qubit unitaries, and the right partial trace `partialTraceRight` on
bipartite qubit matrices under standard Lean axioms:

1. Inductive circuit realization `HasSynthesisCount`, general `(H, W)`-synthesis count
   `gateSynthesisCount`, subadditivity, subgroup-zero characterization, left/right subgroup
   invariance, and homomorphism monotonicity.
2. Single-qubit $T$ gate unitaries `tGateUnitary`, generator set `tGateSet`, and unitary $T$-count
   `tCount`, together with subadditivity, Clifford characterization, left/right Clifford
   invariance, adjoint invariance `tCount_inv`, single-gate value `tCount (tGateUnitary j) = 1`,
   and tensor-extension monotonicity `tCount_tensorMat_one_left`.
3. Right partial trace `partialTraceRight` over ancilla qubits, positive-semidefiniteness
   preservation, Loewner monotonicity, trace invariance, and tensor-product factorization.

## Main definitions

- `PaperLib.QuantumInformation.HasSynthesisCount`,
  `PaperLib.QuantumInformation.gateSynthesisCount`, `PaperLib.QuantumInformation.tGateUnitary`,
  `PaperLib.QuantumInformation.tGateSet`, `PaperLib.QuantumInformation.tCount`.
- `PaperLib.QuantumInformation.partialTraceRight`.

## Main results

- `PaperLib.QuantumInformation.gateSynthesisCount_mul_le`,
  `PaperLib.QuantumInformation.gateSynthesisCount_eq_zero_iff`,
  `PaperLib.QuantumInformation.gateSynthesisCount_mul_left_of_mem`,
  `PaperLib.QuantumInformation.gateSynthesisCount_mul_right_of_mem`,
  `PaperLib.QuantumInformation.gateSynthesisCount_map_le`.
- `PaperLib.QuantumInformation.tCount_mul_le`,
  `PaperLib.QuantumInformation.tCount_eq_zero_iff`,
  `PaperLib.QuantumInformation.tCount_mul_left_of_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.tCount_mul_right_of_mem_cliffordGroup`,
  `PaperLib.QuantumInformation.tCount_inv`,
  `PaperLib.QuantumInformation.tCount_qubitEmbedMat_tGateMat`,
  `PaperLib.QuantumInformation.tCount_tensorMat_one_left`.
- `PaperLib.QuantumInformation.partialTraceRight_posSemidef`,
  `PaperLib.QuantumInformation.partialTraceRight_mono`,
  `PaperLib.QuantumInformation.trace_partialTraceRight`,
  `PaperLib.QuantumInformation.partialTraceRight_tensorMat`.

## References

- S. Bravyi and A. Kitaev, *Universal quantum computation with ideal Clifford gates and noisy
  ancillas*, Physical Review A 71 (2005), 022316, doi:10.1103/PhysRevA.71.022316.
- M. Amy, D. Maslov, M. Mosca, and M. Roetteler, *A Meet-in-the-Middle Algorithm for Fast Synthesis
  of Depth-Optimal Quantum Circuits*, IEEE Transactions on Computer-Aided Design of Integrated
  Circuits and Systems 32 (2013), 818--830, doi:10.1109/TCAD.2013.2244643.
- M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, 10th Anniversary
  Edition, Cambridge University Press, 2010, ISBN 978-1-107-00217-3.
-/

public section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace PaperLib
namespace QuantumInformation

section GateSynthesisAndTCount

/-- Inductive realization predicate for `(H, W)`-synthesis circuits of `W`-count `k`:
`HasSynthesisCount H W k g` holds when `g = c_k w_k ⋯ c_1 w_1 c_0` for some
`c_0, ..., c_k ∈ H` and `w_1, ..., w_k ∈ W`. -/
inductive HasSynthesisCount {G : Type*} [Group G] (H : Subgroup G) (W : Set G) : ℕ → G → Prop
  | zero {c : G} (hc : c ∈ H) : HasSynthesisCount H W 0 c
  | succ {k : ℕ} {g c w : G} (hg : HasSynthesisCount H W k g)
      (hw : w ∈ W) (hc : c ∈ H) : HasSynthesisCount H W (k + 1) (c * w * g)

/-- A `0`-step realization witnesses membership in `H`. -/
@[simp, grind =]
lemma hasSynthesisCount_zero_iff {G : Type*} [Group G] (H : Subgroup G) (W : Set G) (g : G) :
    HasSynthesisCount H W 0 g ↔ g ∈ H :=
  ⟨by rintro ⟨hc⟩; exact hc, HasSynthesisCount.zero⟩

/-- Every generator `w ∈ W` admits a `1`-step `(H, W)`-realization. -/
lemma HasSynthesisCount.of_mem_set {G : Type*} [Group G] {H : Subgroup G} {W : Set G} {w : G}
    (hw : w ∈ W) : HasSynthesisCount H W 1 w := by
  simpa using HasSynthesisCount.succ (HasSynthesisCount.zero H.one_mem) hw H.one_mem

/-- Left multiplication by an element of `H` preserves `W`-synthesis count. -/
lemma HasSynthesisCount.mul_left_of_mem {G : Type*} [Group G] {H : Subgroup G} {W : Set G}
    {k : ℕ} {g h : G} (hh : h ∈ H) (hg : HasSynthesisCount H W k g) :
    HasSynthesisCount H W k (h * g) := by
  cases hg with
  | zero hc => exact .zero (H.mul_mem hh hc)
  | succ hg' hw hc =>
    rw [← mul_assoc, ← mul_assoc]
    exact .succ hg' hw (H.mul_mem hh hc)

/-- Right multiplication by an element of `H` preserves `W`-synthesis count. -/
lemma HasSynthesisCount.mul_right_of_mem {G : Type*} [Group G] {H : Subgroup G} {W : Set G}
    {k : ℕ} {g h : G} (hg : HasSynthesisCount H W k g) (hh : h ∈ H) :
    HasSynthesisCount H W k (g * h) := by
  induction hg with
  | zero hc => exact .zero (H.mul_mem hc hh)
  | succ hg' hw hc ih =>
    rw [mul_assoc]
    exact .succ ih hw hc

/-- Concatenating a `k₁`-step realization and a `k₂`-step realization yields a `(k₁ + k₂)`-step
realization of the product. -/
lemma HasSynthesisCount.mul {G : Type*} [Group G] {H : Subgroup G} {W : Set G}
    {k₁ k₂ : ℕ} {g₁ g₂ : G} (hg₁ : HasSynthesisCount H W k₁ g₁)
    (hg₂ : HasSynthesisCount H W k₂ g₂) :
    HasSynthesisCount H W (k₁ + k₂) (g₁ * g₂) := by
  induction hg₁ with
  | zero hc =>
    rw [zero_add]
    exact hg₂.mul_left_of_mem hc
  | succ hg' hw hc ih =>
    rw [Nat.add_right_comm, mul_assoc]
    exact .succ ih hw hc

/-- Inversion preserves `W`-synthesis count whenever every `w ∈ W` has `w⁻¹ ∈ H * W`. -/
lemma HasSynthesisCount.inv_of_inv_mem_mul {G : Type*} [Group G] {H : Subgroup G} {W : Set G}
    (hinv : ∀ w ∈ W, ∃ c ∈ H, ∃ w' ∈ W, w⁻¹ = c * w') {k : ℕ} {g : G}
    (hg : HasSynthesisCount H W k g) : HasSynthesisCount H W k g⁻¹ := by
  induction hg with
  | zero hc => exact .zero (H.inv_mem hc)
  | @succ k g c w hg' hw hc ih =>
    obtain ⟨c', hc', w', hw', hw_inv⟩ := hinv w hw
    have hstep : HasSynthesisCount H W 1 (c' * w' * c⁻¹) :=
      .succ (.zero (H.inv_mem hc)) hw' hc'
    have hprod : (c * w * g)⁻¹ = g⁻¹ * (c' * w' * c⁻¹) := by
      rw [mul_inv_rev, mul_inv_rev, hw_inv, mul_assoc]
    rw [hprod]
    exact ih.mul hstep

/-- Functoriality of `HasSynthesisCount` under group homomorphisms mapping `H₁` into `H₂` and
`W₁` into `W₂`. -/
lemma HasSynthesisCount.map {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {W₁ : Set G₁} {W₂ : Set G₂}
    (φ : G₁ →* G₂) (hH : ∀ h ∈ H₁, φ h ∈ H₂) (hW : ∀ w ∈ W₁, φ w ∈ W₂)
    {k : ℕ} {g : G₁} (hg : HasSynthesisCount H₁ W₁ k g) :
    HasSynthesisCount H₂ W₂ k (φ g) := by
  induction hg with
  | zero hc => exact .zero (hH _ hc)
  | succ hg' hw hc ih =>
    rw [map_mul, map_mul]
    exact .succ ih (hW _ hw) (hH _ hc)

/-- The `W`-synthesis count $t_W(g) \in \mathbb{N} \cup \{\infty\}$ of an element `g : G` relative
to a subgroup `H : Subgroup G` and generator set `W : Set G`. -/
noncomputable def gateSynthesisCount {G : Type*} [Group G] (H : Subgroup G) (W : Set G)
    (g : G) : WithTop ℕ :=
  sInf {m : WithTop ℕ | ∃ k : ℕ, m = (k : WithTop ℕ) ∧ HasSynthesisCount H W k g}

/-- Definitional expansion of `gateSynthesisCount`. -/
lemma gateSynthesisCount_def {G : Type*} [Group G] (H : Subgroup G) (W : Set G) (g : G) :
    gateSynthesisCount H W g =
      sInf {m : WithTop ℕ | ∃ k : ℕ, m = (k : WithTop ℕ) ∧ HasSynthesisCount H W k g} := by rfl

/-- Any `k`-step `(H, W)`-realization bounds `gateSynthesisCount H W g` above by `k`. -/
lemma gateSynthesisCount_le_of_hasSynthesisCount {G : Type*} [Group G] {H : Subgroup G}
    {W : Set G} {k : ℕ} {g : G} (hg : HasSynthesisCount H W k g) :
    gateSynthesisCount H W g ≤ (k : WithTop ℕ) :=
  sInf_le ⟨k, rfl, hg⟩

private lemma exists_nat_of_sInf_withTop_nat_eq_coe {S : Set (WithTop ℕ)}
    {k : ℕ} (hsInf : sInf S = (k : WithTop ℕ)) :
    (k : WithTop ℕ) ∈ S := by
  have hne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hsInf
  have hmem := csInf_mem hne
  rwa [hsInf] at hmem

/-- If `gateSynthesisCount H W g = k` for `k : ℕ`, then `g` admits a `k`-step realization. -/
lemma exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe {G : Type*} [Group G]
    {H : Subgroup G} {W : Set G} {g : G} {k : ℕ}
    (hk : gateSynthesisCount H W g = (k : WithTop ℕ)) :
    HasSynthesisCount H W k g := by
  obtain ⟨m, hm, hg⟩ := exists_nat_of_sInf_withTop_nat_eq_coe hk
  exact Nat.cast_injective hm ▸ hg

/-- Subadditivity of `gateSynthesisCount` under group multiplication. -/
theorem gateSynthesisCount_mul_le {G : Type*} [Group G] (H : Subgroup G) (W : Set G)
    (g₁ g₂ : G) :
    gateSynthesisCount H W (g₁ * g₂) ≤ gateSynthesisCount H W g₁ + gateSynthesisCount H W g₂ := by
  cases h₁ : gateSynthesisCount H W g₁ with
  | top => simp
  | coe k₁ =>
    cases h₂ : gateSynthesisCount H W g₂ with
    | top => simp
    | coe k₂ =>
      rw [← WithTop.coe_add]
      exact gateSynthesisCount_le_of_hasSynthesisCount
        ((exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h₁).mul
          (exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h₂))

/-- `gateSynthesisCount H W g = 0` if and only if `g ∈ H`. -/
theorem gateSynthesisCount_eq_zero_iff {G : Type*} [Group G] (H : Subgroup G) (W : Set G)
    (g : G) :
    gateSynthesisCount H W g = 0 ↔ g ∈ H := by
  constructor
  · intro h0
    exact (hasSynthesisCount_zero_iff H W g).mp
      (exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe (by simpa using h0))
  · intro hg
    have hle : gateSynthesisCount H W g ≤ (0 : ℕ) :=
      gateSynthesisCount_le_of_hasSynthesisCount (HasSynthesisCount.zero (W := W) hg)
    exact le_antisymm (by simpa using hle) bot_le

/-- Left multiplication by an element of `H` leaves `gateSynthesisCount H W` invariant. -/
theorem gateSynthesisCount_mul_left_of_mem {G : Type*} [Group G] (H : Subgroup G) (W : Set G)
    {h : G} (hh : h ∈ H) (g : G) :
    gateSynthesisCount H W (h * g) = gateSynthesisCount H W g := by
  refine le_antisymm ?_ ?_
  · calc gateSynthesisCount H W (h * g)
        ≤ gateSynthesisCount H W h + gateSynthesisCount H W g := gateSynthesisCount_mul_le H W h g
      _ = gateSynthesisCount H W g := by
          rw [(gateSynthesisCount_eq_zero_iff H W h).mpr hh, zero_add]
  · calc gateSynthesisCount H W g
        = gateSynthesisCount H W (h⁻¹ * (h * g)) := by rw [inv_mul_cancel_left]
      _ ≤ gateSynthesisCount H W h⁻¹ + gateSynthesisCount H W (h * g) :=
          gateSynthesisCount_mul_le H W h⁻¹ (h * g)
      _ = gateSynthesisCount H W (h * g) := by
          rw [(gateSynthesisCount_eq_zero_iff H W h⁻¹).mpr (H.inv_mem hh), zero_add]

/-- Right multiplication by an element of `H` leaves `gateSynthesisCount H W` invariant. -/
theorem gateSynthesisCount_mul_right_of_mem {G : Type*} [Group G] (H : Subgroup G) (W : Set G)
    (g : G) {h : G} (hh : h ∈ H) :
    gateSynthesisCount H W (g * h) = gateSynthesisCount H W g := by
  refine le_antisymm ?_ ?_
  · calc gateSynthesisCount H W (g * h)
        ≤ gateSynthesisCount H W g + gateSynthesisCount H W h := gateSynthesisCount_mul_le H W g h
      _ = gateSynthesisCount H W g := by
          rw [(gateSynthesisCount_eq_zero_iff H W h).mpr hh, add_zero]
  · calc gateSynthesisCount H W g
        = gateSynthesisCount H W ((g * h) * h⁻¹) := by rw [mul_inv_cancel_right]
      _ ≤ gateSynthesisCount H W (g * h) + gateSynthesisCount H W h⁻¹ :=
          gateSynthesisCount_mul_le H W (g * h) h⁻¹
      _ = gateSynthesisCount H W (g * h) := by
          rw [(gateSynthesisCount_eq_zero_iff H W h⁻¹).mpr (H.inv_mem hh), add_zero]

/-- Monotonicity of `gateSynthesisCount` under group homomorphisms. -/
theorem gateSynthesisCount_map_le {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {W₁ : Set G₁} {W₂ : Set G₂}
    (φ : G₁ →* G₂) (hH : ∀ h ∈ H₁, φ h ∈ H₂) (hW : ∀ w ∈ W₁, φ w ∈ W₂) (g : G₁) :
    gateSynthesisCount H₂ W₂ (φ g) ≤ gateSynthesisCount H₁ W₁ g := by
  cases h : gateSynthesisCount H₁ W₁ g with
  | top => exact le_top
  | coe k =>
    exact gateSynthesisCount_le_of_hasSynthesisCount
      ((exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h).map φ hH hW)

/-- Single-qubit $T$ gate embedded at qubit `j : Fin n` as an element of
`Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
@[expose]
noncomputable def tGateUnitary {n : ℕ} (j : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨qubitEmbedMat j tGateMat, qubitEmbedMat_mem_unitaryGroup j tGateMat_mem_unitaryGroup⟩

/-- Definitional expansion of `tGateUnitary`. -/
lemma tGateUnitary_def {n : ℕ} (j : Fin n) :
    tGateUnitary j =
      ⟨qubitEmbedMat j tGateMat, qubitEmbedMat_mem_unitaryGroup j tGateMat_mem_unitaryGroup⟩ := by
        rfl

/-- Underlying matrix of `tGateUnitary j`. -/
@[simp, grind =]
lemma coe_tGateUnitary {n : ℕ} (j : Fin n) : (tGateUnitary j).val = qubitEmbedMat j tGateMat := by
  rfl

/-- Set $W_T = \{T^{(j)} : j < n\}$ of single-qubit $T$ gates on `n` qubits. -/
@[expose]
noncomputable def tGateSet (n : ℕ) : Set (Matrix.unitaryGroup (Fin n → Bool) ℂ) :=
  Set.range tGateUnitary

/-- Definitional expansion of `tGateSet`. -/
lemma tGateSet_def (n : ℕ) : tGateSet n = Set.range tGateUnitary := by rfl

/-- Membership characterization for `tGateSet n`. -/
@[grind =]
lemma mem_tGateSet_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    U ∈ tGateSet n ↔ ∃ j : Fin n, tGateUnitary j = U := by rfl

/-- Unitary $T$-count $t(U) \in \mathbb{N} \cup \{\infty\}$ of an `n`-qubit unitary `U`, defined as
the `(cliffordGroup n, tGateSet n)`-synthesis count. -/
@[expose]
noncomputable def tCount {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) : WithTop ℕ :=
  gateSynthesisCount (cliffordGroup n) (tGateSet n) U

/-- Definitional expansion of `tCount`. -/
lemma tCount_def {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount U = gateSynthesisCount (cliffordGroup n) (tGateSet n) U := by rfl

/-- Subadditivity of $T$-count: $t(UV) \le t(U) + t(V)$. -/
theorem tCount_mul_le {n : ℕ} (U V : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount (U * V) ≤ tCount U + tCount V :=
  gateSynthesisCount_mul_le (cliffordGroup n) (tGateSet n) U V

/-- Clifford characterization of $T$-count: $t(U) = 0 \iff U \in \mathcal{C}_n$. -/
theorem tCount_eq_zero_iff {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount U = 0 ↔ U ∈ cliffordGroup n :=
  gateSynthesisCount_eq_zero_iff (cliffordGroup n) (tGateSet n) U

/-- Left Clifford invariance of $T$-count: $t(CU) = t(U)$ for $C \in \mathcal{C}_n$. -/
theorem tCount_mul_left_of_mem_cliffordGroup {n : ℕ}
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount (C * U) = tCount U :=
  gateSynthesisCount_mul_left_of_mem (cliffordGroup n) (tGateSet n) hC U

/-- Right Clifford invariance of $T$-count: $t(UC) = t(U)$ for $C \in \mathcal{C}_n$. -/
theorem tCount_mul_right_of_mem_cliffordGroup {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {C : Matrix.unitaryGroup (Fin n → Bool) ℂ} (hC : C ∈ cliffordGroup n) :
    tCount (U * C) = tCount U :=
  gateSynthesisCount_mul_right_of_mem (cliffordGroup n) (tGateSet n) U hC

private lemma phaseSMat_conjTranspose_mul_tGateMat : phaseSMatᴴ * tGateMat = tGateMatᴴ := by
  have hS : phaseSMatᴴ * phaseSMat = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using
      phaseSMat_mem_unitaryGroup
  have hT : tGateMat * tGateMatᴴ = 1 := by
    simpa [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] using
      tGateMat_mem_unitaryGroup
  calc phaseSMatᴴ * tGateMat
      = (phaseSMatᴴ * tGateMat) * (tGateMat * tGateMatᴴ) := by rw [hT, Matrix.mul_one]
    _ = phaseSMatᴴ * (tGateMat * tGateMat) * tGateMatᴴ := by simp only [Matrix.mul_assoc]
    _ = (phaseSMatᴴ * phaseSMat) * tGateMatᴴ := by rw [tGateMat_mul_self]
    _ = tGateMatᴴ := by rw [hS, Matrix.one_mul]

private lemma tGateUnitary_inv_decomp {n : ℕ} (j : Fin n) :
    ∃ C ∈ cliffordGroup n, (tGateUnitary j)⁻¹ = C * tGateUnitary j := by
  let S_j : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
    ⟨qubitEmbedMat j phaseSMat, qubitEmbedMat_mem_unitaryGroup j phaseSMat_mem_unitaryGroup⟩
  refine ⟨S_j⁻¹, (cliffordGroup n).inv_mem (qubitEmbedMat_phaseSMat_mem_cliffordGroup n j), ?_⟩
  ext x y
  have hTinv : ((tGateUnitary j)⁻¹).val = (qubitEmbedMat j tGateMat)ᴴ := by
    change star (tGateUnitary j).val = _; rw [Matrix.star_eq_conjTranspose, coe_tGateUnitary]
  have hSinv : (S_j⁻¹).val = (qubitEmbedMat j phaseSMat)ᴴ := by
    change star S_j.val = _; rw [Matrix.star_eq_conjTranspose]
  change ((tGateUnitary j)⁻¹).val x y = ((S_j⁻¹).val * (tGateUnitary j).val) x y
  rw [hTinv, hSinv, coe_tGateUnitary, ← qubitEmbedMat_conjTranspose, ← qubitEmbedMat_conjTranspose,
    ← qubitEmbedMat_mul, phaseSMat_conjTranspose_mul_tGateMat]

private lemma tCount_inv_le {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount U⁻¹ ≤ tCount U := by
  cases h : tCount U with
  | top => exact le_top
  | coe k =>
    refine gateSynthesisCount_le_of_hasSynthesisCount
      ((exists_hasSynthesisCount_of_gateSynthesisCount_eq_coe h).inv_of_inv_mem_mul ?_)
    rintro _ ⟨j, rfl⟩
    obtain ⟨C, hC, hdecomp⟩ := tGateUnitary_inv_decomp j
    exact ⟨C, hC, tGateUnitary j, ⟨j, rfl⟩, hdecomp⟩

/-- Adjoint invariance of $T$-count: $t(U^\dagger) = t(U)$. -/
theorem tCount_inv {n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount U⁻¹ = tCount U :=
  le_antisymm (tCount_inv_le U) (by simpa using tCount_inv_le U⁻¹)

/-- Every single-qubit $T$ gate $T^{(j)}$ has $T$-count equal to `1`. -/
theorem tCount_qubitEmbedMat_tGateMat {n : ℕ} (j : Fin n) :
    tCount (tGateUnitary j) = 1 := by
  have hle : tCount (tGateUnitary j) ≤ 1 :=
    gateSynthesisCount_le_of_hasSynthesisCount
      (HasSynthesisCount.of_mem_set (H := cliffordGroup n) (W := tGateSet n) ⟨j, rfl⟩)
  have hne : tCount (tGateUnitary j) ≠ 0 := by
    rw [ne_eq, tCount_eq_zero_iff]; exact qubitEmbedMat_tGateMat_not_mem_cliffordGroup j
  cases h : tCount (tGateUnitary j) with
  | top => rw [h] at hle; exact absurd hle (by simp)
  | coe k =>
    rcases k with _ | _ | k
    · exact absurd h hne
    · rfl
    · rw [h] at hle; exact absurd (WithTop.coe_le_coe.mp hle) (by omega)

private noncomputable def tensorOneLeftUnitaryHom (m n : ℕ) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ →*
      Matrix.unitaryGroup (Fin (m + n) → Bool) ℂ where
  toFun U := ⟨tensorMat 1 U.val,
    tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.property⟩
  map_one' := Subtype.ext tensorMat_one
  map_mul' U V := Subtype.ext (by
    change tensorMat (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (U.val * V.val) =
      tensorMat 1 U.val * tensorMat 1 V.val
    rw [tensorMat_mul, Matrix.one_mul])

private lemma tensorMat_one_left_qubitEmbedMat {m n : ℕ} (j : Fin n) (A : Matrix Bool Bool ℂ) :
    tensorMat (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (qubitEmbedMat j A) =
      qubitEmbedMat (Fin.natAdd m j) A := by
  ext x y
  rw [tensorMat_apply, qubitEmbedMat_apply, qubitEmbedMat_apply, Matrix.one_apply]
  have hiff : (∀ r : Fin (m + n), r ≠ Fin.natAdd m j → x r = y r) ↔
      ((fun i : Fin m ↦ x (Fin.castAdd n i)) = (fun i : Fin m ↦ y (Fin.castAdd n i)) ∧
        ∀ k : Fin n, k ≠ j → x (Fin.natAdd m k) = y (Fin.natAdd m k)) := by
    constructor
    · intro h
      refine ⟨funext fun i ↦ h (Fin.castAdd n i) ?_,
        fun k hk ↦ h (Fin.natAdd m k) (fun h' ↦ hk (Fin.natAdd_inj m |>.mp h'))⟩
      intro h'
      have hv := congrArg Fin.val h'
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    · rintro ⟨h1, h2⟩ r hr
      exact Fin.addCases (motive := fun r ↦ r ≠ Fin.natAdd m j → x r = y r)
        (fun i _ ↦ congrFun h1 i)
        (fun k hk ↦ h2 k (fun hkj ↦ hk (by subst hkj; rfl))) r hr
  by_cases h : ∀ r : Fin (m + n), r ≠ Fin.natAdd m j → x r = y r
  · obtain ⟨h1, h2⟩ := hiff.mp h
    simp [eq_true h, eq_true h1, eq_true h2]
  · have hnot := mt hiff.mpr h
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · simp [eq_false h, eq_false h1]
    · simp [eq_false h, eq_false h2]

/-- Extending a unitary by the identity tensor factor on the left does not increase its
$T$-count: $t(I_{2^m} \otimes U) \le t(U)$. -/
theorem tCount_tensorMat_one_left {m n : ℕ} (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
    tCount ⟨tensorMat (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) U.val,
      tensorMat_mem_unitaryGroup (Submonoid.one_mem _) U.property⟩ ≤
      tCount U := by
  refine gateSynthesisCount_map_le (tensorOneLeftUnitaryHom m n) ?_ ?_ U
  · intro C hC
    exact tensorMat_mem_cliffordGroup (U := (1 : Matrix.unitaryGroup (Fin m → Bool) ℂ))
      (Subgroup.one_mem (cliffordGroup m)) hC
  · rintro _ ⟨j, rfl⟩
    refine ⟨Fin.natAdd m j, Subtype.ext ?_⟩
    exact (tensorMat_one_left_qubitEmbedMat j tGateMat).symm

end GateSynthesisAndTCount

section PartialTrace

/-- Partial trace $\mathrm{Tr}_a$ over the last $a$ qubits of an $(n + a)$-qubit matrix. -/
def partialTraceRight (n a : ℕ) :
    Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ →ₗ[ℂ]
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ where
  toFun M := Matrix.of fun x y ↦ ∑ z : Fin a → Bool, M (Fin.append x z) (Fin.append y z)
  map_add' M₁ M₂ := by ext x y; simp [Finset.sum_add_distrib]
  map_smul' c M := by ext x y; simp [Finset.mul_sum]

/-- Entrywise evaluation of `partialTraceRight`. -/
@[simp, grind =]
lemma partialTraceRight_apply (n a : ℕ)
    (M : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) (x y : Fin n → Bool) :
    partialTraceRight n a M x y = ∑ z : Fin a → Bool, M (Fin.append x z) (Fin.append y z) := by rfl

/-- `partialTraceRight` commutes with conjugate transpose. -/
@[simp]
lemma partialTraceRight_conjTranspose (n a : ℕ)
    (M : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) :
    (partialTraceRight n a M)ᴴ = partialTraceRight n a Mᴴ := by
  ext x y; simp [Matrix.conjTranspose_apply]

/-- `partialTraceRight n a` preserves positive semidefiniteness. -/
theorem partialTraceRight_posSemidef (n a : ℕ)
    {M : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ} (hM : M.PosSemidef) :
    (partialTraceRight n a M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, partialTraceRight_conjTranspose, hM.1.eq], fun v ↦ ?_⟩
  let w (z : Fin a → Bool) : (Fin (n + a) → Bool) → ℂ := fun u ↦
    if (splitBitEquiv n a u).2 = z then v (splitBitEquiv n a u).1 else 0
  have hw_append (z z' : Fin a → Bool) (x : Fin n → Bool) :
      w z (Fin.append x z') = if z' = z then v x else 0 := by
    have h1 : (splitBitEquiv n a (Fin.append x z')).1 = x :=
      funext fun i ↦ Fin.append_left x z' i
    have h2 : (splitBitEquiv n a (Fin.append x z')).2 = z' :=
      funext fun j ↦ Fin.append_right x z' j
    dsimp only [w]
    rw [h1, h2]
  have hterm (z : Fin a → Bool) :
      star (w z) ⬝ᵥ M.mulVec (w z) =
        ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          star (v x) * (M (Fin.append x z) (Fin.append y z) * v y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Equiv.sum_comp (splitBitEquiv n a).symm
      (fun u ↦ star (w z u) * ∑ j, M u j * w z j), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [splitBitEquiv_symm_apply, hw_append]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]
      rw [← Equiv.sum_comp (splitBitEquiv n a).symm
        (fun u ↦ M (Fin.append x z) u * w z u), Fintype.sum_prod_type]
      simp only [splitBitEquiv_symm_apply, hw_append]
      have hinner : ∀ x' : Fin n → Bool,
          (∑ z' : Fin a → Bool,
            M (Fin.append x z) (Fin.append x' z') * (if z' = z then v x' else 0)) =
            M (Fin.append x z) (Fin.append x' z) * v x' := by
        intro x'
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hz'; simp [hz']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      simp_rw [hinner, Finset.mul_sum]
    · intro y _ hy; simp [hy]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hsum :
      star v ⬝ᵥ (partialTraceRight n a M).mulVec v =
        ∑ z : Fin a → Bool, star (w z) ⬝ᵥ M.mulVec (w z) := by
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, partialTraceRight_apply]
    have hdist :
        (∑ x : Fin n → Bool, star (v x) * ∑ y : Fin n → Bool,
          (∑ z : Fin a → Bool, M (Fin.append x z) (Fin.append y z)) * v y) =
          ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, ∑ z : Fin a → Bool,
            star (v x) * (M (Fin.append x z) (Fin.append y z) * v y) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [hdist]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hsum]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  have hwz := hM.2 (Finsupp.equivFunOnFinite.symm (w z))
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hwz
  refine le_trans hwz (le_of_eq ?_)
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finset.mul_sum, mul_assoc]

/-- `partialTraceRight n a` is monotone in the Loewner positive-semidefinite order. -/
theorem partialTraceRight_mono (n a : ℕ)
    {M₁ M₂ : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ} (h : M₁ ≤ M₂) :
    partialTraceRight n a M₁ ≤ partialTraceRight n a M₂ := by
  rw [Matrix.le_iff] at h ⊢; rw [← map_sub]; exact partialTraceRight_posSemidef n a h

/-- Total trace invariance of `partialTraceRight`:
$\mathrm{Tr}(\mathrm{Tr}_a(M)) = \mathrm{Tr}(M)$. -/
theorem trace_partialTraceRight (n a : ℕ)
    (M : Matrix (Fin (n + a) → Bool) (Fin (n + a) → Bool) ℂ) :
    (partialTraceRight n a M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply]
  rw [← Equiv.sum_comp (splitBitEquiv n a).symm (fun u ↦ M u u), Fintype.sum_prod_type]; rfl

/-- Partial trace of a tensor product: $\mathrm{Tr}_a(A \otimes B) = \mathrm{Tr}(B)\,A$. -/
theorem partialTraceRight_tensorMat {n a : ℕ}
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (B : Matrix (Fin a → Bool) (Fin a → Bool) ℂ) :
    partialTraceRight n a (tensorMat A B) = B.trace • A := by
  ext x y
  simp only [partialTraceRight_apply, tensorMat_apply, Matrix.smul_apply, Matrix.trace,
    Matrix.diag_apply, smul_eq_mul]
  have hterm : ∀ z : Fin a → Bool,
      A (fun i ↦ Fin.append x z (Fin.castAdd a i)) (fun i ↦ Fin.append y z (Fin.castAdd a i)) *
          B (fun j ↦ Fin.append x z (Fin.natAdd n j)) (fun j ↦ Fin.append y z (Fin.natAdd n j)) =
        A x y * B z z := fun z ↦ by
    rw [show (fun i ↦ Fin.append x z (Fin.castAdd a i)) = x from funext (Fin.append_left x z),
      show (fun i ↦ Fin.append y z (Fin.castAdd a i)) = y from funext (Fin.append_left y z),
      show (fun j ↦ Fin.append x z (Fin.natAdd n j)) = z from funext (Fin.append_right x z),
      show (fun j ↦ Fin.append y z (Fin.natAdd n j)) = z from funext (Fin.append_right y z)]
  simp_rw [hterm, ← Finset.mul_sum]; ring


end PartialTrace

end QuantumInformation
end PaperLib
