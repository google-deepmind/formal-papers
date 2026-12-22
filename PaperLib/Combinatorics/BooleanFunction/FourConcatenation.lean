module

public import PaperLib.Combinatorics.BooleanFunction.DirectionalDerivative

/-!
# Canonical Boolean and Vectorial Four-Concatenation and Dual-Bent Criterion

This module formalizes the coordinate block splitting
$\mathbb{F}_2^{n+2} \simeq \mathbb{F}_2^n \times \mathbb{F}_2 \times \mathbb{F}_2$, canonical
Boolean and vectorial four-concatenation, multilinear and directional-derivative slice expansions,
even-dimension wrappers on $\mathbb{F}_2^{2(m+1)}$, and the Walsh–Hadamard spectrum and
Hodžić–Pasalic–Wei dual-bent criterion for four-concatenations:

1. **Block splitting $\mathbb{F}_2^{n+2} \simeq \mathbb{F}_2^n \times \mathbb{F}_2 \times
   \mathbb{F}_2$ and canonical four-concatenation**:
   coordinate projections `BooleanFunction.fourConcatHead`, `BooleanFunction.fourConcatBit1`,
   `BooleanFunction.fourConcatBit2`, block constructor `BooleanFunction.fourConcatVec`, bundled
   equivalence `BooleanFunction.fourConcatEquiv`, dot-product and fiber-sum decompositions,
   vectorial and Boolean four-concatenations `BooleanFunction.vecFourConcat` and
   `BooleanFunction.fourConcat`, multilinear expansion formulas, first- and second-order
   directional derivative slice formulas, and even-dimension wrappers
   `BooleanFunction.evenFourConcatVec`, `BooleanFunction.evenVecFourConcat`, and
   `BooleanFunction.evenFourConcat`.
2. **Walsh–Hadamard spectrum, Hodžić–Pasalic–Wei dual-bent criterion, and explicit bent dual**:
   exact Walsh–Hadamard formulas `BooleanFunction.walshHadamardInt_fourConcat` and
   `BooleanFunction.walshHadamardInt_evenFourConcat`, the dual-bent parity characterizations
   `BooleanFunction.isBentZMod2_fourConcat_iff` and
   `BooleanFunction.isBentZMod2_evenFourConcat_iff`, the explicit dual formula
   `BooleanFunction.bentDualZMod2_evenFourConcat_evenFourConcatVec`, and concrete positive and
   negative benchmark witnesses on $\mathbb{F}_2^4$.

## Main declarations

- `BooleanFunction.fourConcatHead`, `BooleanFunction.fourConcatBit1`,
  `BooleanFunction.fourConcatBit2`, `BooleanFunction.fourConcatVec`,
  `BooleanFunction.fourConcatEquiv`, `BooleanFunction.dotProduct_fourConcatVec`,
  `BooleanFunction.forall_fourConcat_iff`, `BooleanFunction.sum_univ_fourConcat`.
- `BooleanFunction.vecFourConcat`, `BooleanFunction.fourConcat`,
  `BooleanFunction.vecFourConcat_fourConcatVec_eq`, `BooleanFunction.fourConcat_fourConcatVec_eq`,
  `BooleanFunction.firstDeriv_vecFourConcat_zero_zero`,
  `BooleanFunction.secondDeriv_vecFourConcat_zero_zero`,
  `BooleanFunction.firstDeriv_vecFourConcat_zero_one`,
  `BooleanFunction.firstDeriv_vecFourConcat_one_zero`,
  `BooleanFunction.firstDeriv_vecFourConcat_one_one`,
  `BooleanFunction.secondDeriv_vecFourConcat_zero_one_one_zero_apply`.
- `BooleanFunction.evenFourConcatVec`, `BooleanFunction.evenVecFourConcat`,
  `BooleanFunction.evenFourConcat`, `BooleanFunction.dotProduct_evenFourConcatVec`,
  `BooleanFunction.forall_evenFourConcat_iff`, `BooleanFunction.sum_univ_evenFourConcat`.
- `BooleanFunction.walshHadamardInt_fourConcat`,
  `BooleanFunction.walshHadamardInt_evenFourConcat`,
  `BooleanFunction.isBentZMod2_fourConcat_iff`,
  `BooleanFunction.isBentZMod2_evenFourConcat_iff`,
  `BooleanFunction.bentDualZMod2_evenFourConcat_evenFourConcatVec`,
  `BooleanFunction.isBentZMod2_evenFourConcat_mul_fin_two`,
  `BooleanFunction.not_isBentZMod2_evenFourConcat_self_mul_fin_two`.

## References

* Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang, Haixia Zhao, *Almost
  Maiorana-McFarland bent functions*, arXiv:2508.14265 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

open Finset

/-! ### Block Splitting $\mathbb{F}_2^{n+2} \simeq \mathbb{F}_2^n \times \mathbb{F}_2^2$ -/

section BlockSplitting

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

private lemma add_self_zmod2 {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] (x : G) :
    x + x = 0 := by
  simpa [add_smul] using (by rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul] :
    ((1 : ZMod 2) + 1) • x = 0)

private lemma sum_univ_zmod2 {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    (∑ z : ZMod 2, g z) = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext z; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    exact zmod2_eq_zero_or_one z
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

/-- First-block projection $\mathbb{F}_2^{n+2} \to \mathbb{F}_2^n$ extracting the initial $n$
coordinates $z_0, \dots, z_{n-1}$. -/
@[expose]
def fourConcatHead {n : ℕ} (z : Fin (n + 2) → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ z (Fin.castAdd 2 i)

lemma fourConcatHead_def {n : ℕ} (z : Fin (n + 2) → ZMod 2) :
    fourConcatHead z = fun i ↦ z (Fin.castAdd 2 i) := rfl

@[simp, grind =] lemma fourConcatHead_apply {n : ℕ} (z : Fin (n + 2) → ZMod 2) (i : Fin n) :
    fourConcatHead z i = z (Fin.castAdd 2 i) := rfl

/-- Penultimate coordinate projection $\mathbb{F}_2^{n+2} \to \mathbb{F}_2$ extracting $z_n$. -/
@[expose]
def fourConcatBit1 {n : ℕ} (z : Fin (n + 2) → ZMod 2) : ZMod 2 := z (Fin.natAdd n 0)

lemma fourConcatBit1_def {n : ℕ} (z : Fin (n + 2) → ZMod 2) :
    fourConcatBit1 z = z (Fin.natAdd n 0) := rfl

/-- Final coordinate projection $\mathbb{F}_2^{n+2} \to \mathbb{F}_2$ extracting $z_{n+1}$. -/
@[expose]
def fourConcatBit2 {n : ℕ} (z : Fin (n + 2) → ZMod 2) : ZMod 2 := z (Fin.natAdd n 1)

lemma fourConcatBit2_def {n : ℕ} (z : Fin (n + 2) → ZMod 2) :
    fourConcatBit2 z = z (Fin.natAdd n 1) := rfl

/-- Block vector constructor $\mathbb{F}_2^n \times \mathbb{F}_2 \times \mathbb{F}_2 \to
\mathbb{F}_2^{n+2}$ assembling $(x, z_1, z_2)$ via `Fin.addCases`. -/
@[expose]
def fourConcatVec {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) : Fin (n + 2) → ZMod 2 :=
  Fin.addCases x ![z₁, z₂]

lemma fourConcatVec_def {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcatVec x z₁ z₂ = Fin.addCases x ![z₁, z₂] := rfl

@[simp, grind =] lemma fourConcatVec_castAdd {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2)
    (i : Fin n) : fourConcatVec x z₁ z₂ (Fin.castAdd 2 i) = x i := by simp [fourConcatVec_def]

@[simp, grind =] lemma fourConcatVec_natAdd_zero {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcatVec x z₁ z₂ (Fin.natAdd n 0) = z₁ := by simp [fourConcatVec_def]

@[simp, grind =] lemma fourConcatVec_natAdd_one {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcatVec x z₁ z₂ (Fin.natAdd n 1) = z₂ := by simp [fourConcatVec_def]

@[simp, grind =] lemma fourConcatHead_fourConcatVec {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcatHead (fourConcatVec x z₁ z₂) = x := by ext i; simp

@[simp, grind =] lemma fourConcatBit1_fourConcatVec {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcatBit1 (fourConcatVec x z₁ z₂) = z₁ := by
  rw [fourConcatBit1_def, fourConcatVec_natAdd_zero]

@[simp, grind =] lemma fourConcatBit2_fourConcatVec {n : ℕ} (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcatBit2 (fourConcatVec x z₁ z₂) = z₂ := by
  rw [fourConcatBit2_def, fourConcatVec_natAdd_one]

/-- Reassembling a vector in $\mathbb{F}_2^{n+2}$ from its initial block and final two bits
recovers the vector. -/
@[simp, grind =] lemma fourConcatVec_eta {n : ℕ} (z : Fin (n + 2) → ZMod 2) :
    fourConcatVec (fourConcatHead z) (fourConcatBit1 z) (fourConcatBit2 z) = z := by
  ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ ?_) k
  fin_cases j <;> simp [fourConcatBit1_def, fourConcatBit2_def]

@[simp, grind =] lemma fourConcatHead_zero {n : ℕ} :
    fourConcatHead (0 : Fin (n + 2) → ZMod 2) = 0 := rfl

lemma fourConcatHead_add {n : ℕ} (z w : Fin (n + 2) → ZMod 2) :
    fourConcatHead (z + w) = fourConcatHead z + fourConcatHead w := rfl

@[simp, grind =] lemma fourConcatBit1_zero {n : ℕ} :
    fourConcatBit1 (0 : Fin (n + 2) → ZMod 2) = 0 := rfl

lemma fourConcatBit1_add {n : ℕ} (z w : Fin (n + 2) → ZMod 2) :
    fourConcatBit1 (z + w) = fourConcatBit1 z + fourConcatBit1 w := rfl

@[simp, grind =] lemma fourConcatBit2_zero {n : ℕ} :
    fourConcatBit2 (0 : Fin (n + 2) → ZMod 2) = 0 := rfl

lemma fourConcatBit2_add {n : ℕ} (z w : Fin (n + 2) → ZMod 2) :
    fourConcatBit2 (z + w) = fourConcatBit2 z + fourConcatBit2 w := rfl

/-- Injectivity characterization of `BooleanFunction.fourConcatVec`. -/
@[simp, grind =] lemma fourConcatVec_inj {n : ℕ} {x x' : Fin n → ZMod 2} {z₁ z₁' z₂ z₂' : ZMod 2} :
    fourConcatVec x z₁ z₂ = fourConcatVec x' z₁' z₂' ↔ x = x' ∧ z₁ = z₁' ∧ z₂ = z₂' := by
  refine ⟨fun h ↦ ?_, fun ⟨hx, hz₁, hz₂⟩ ↦ by rw [hx, hz₁, hz₂]⟩
  have hx := congrArg fourConcatHead h
  have hz₁ := congrArg fourConcatBit1 h
  have hz₂ := congrArg fourConcatBit2 h
  simp only [fourConcatHead_fourConcatVec, fourConcatBit1_fourConcatVec,
    fourConcatBit2_fourConcatVec] at hx hz₁ hz₂
  exact ⟨hx, hz₁, hz₂⟩

/-- `BooleanFunction.fourConcatVec` sends $(0, 0, 0)$ to $0 \in \mathbb{F}_2^{n+2}$. -/
@[simp, grind =] lemma fourConcatVec_zero {n : ℕ} : fourConcatVec (0 : Fin n → ZMod 2) 0 0 = 0 := by
  rw [← fourConcatVec_eta (0 : Fin (n + 2) → ZMod 2), fourConcatHead_zero, fourConcatBit1_zero,
    fourConcatBit2_zero]

/-- `BooleanFunction.fourConcatVec` preserves coordinatewise addition. -/
lemma fourConcatVec_add {n : ℕ} (x x' : Fin n → ZMod 2) (z₁ z₁' z₂ z₂' : ZMod 2) :
    fourConcatVec (x + x') (z₁ + z₁') (z₂ + z₂') =
      fourConcatVec x z₁ z₂ + fourConcatVec x' z₁' z₂' := by
  ext k; refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by fin_cases j <;> simp) k

@[simp, grind =] lemma add_fourConcatVec {n : ℕ} (x x' : Fin n → ZMod 2) (z₁ z₁' z₂ z₂' : ZMod 2) :
    fourConcatVec x z₁ z₂ + fourConcatVec x' z₁' z₂' =
      fourConcatVec (x + x') (z₁ + z₁') (z₂ + z₂') :=
  (fourConcatVec_add x x' z₁ z₁' z₂ z₂').symm

/-- Bundled equivalence $\mathbb{F}_2^n \times \mathbb{F}_2 \times \mathbb{F}_2 \simeq
\mathbb{F}_2^{n+2}$ induced by `BooleanFunction.fourConcatVec`. -/
@[expose]
def fourConcatEquiv (n : ℕ) :
    ((Fin n → ZMod 2) × ZMod 2 × ZMod 2) ≃ (Fin (n + 2) → ZMod 2) where
  toFun p := fourConcatVec p.1 p.2.1 p.2.2
  invFun z := (fourConcatHead z, fourConcatBit1 z, fourConcatBit2 z)
  left_inv p := by rcases p with ⟨x, z₁, z₂⟩; simp
  right_inv z := fourConcatVec_eta z

@[simp, grind =] lemma fourConcatEquiv_apply {n : ℕ} (p : (Fin n → ZMod 2) × ZMod 2 × ZMod 2) :
    fourConcatEquiv n p = fourConcatVec p.1 p.2.1 p.2.2 := rfl

@[simp, grind =] lemma fourConcatEquiv_symm_apply {n : ℕ} (z : Fin (n + 2) → ZMod 2) :
    (fourConcatEquiv n).symm z = (fourConcatHead z, fourConcatBit1 z, fourConcatBit2 z) := rfl

/-- Standard dot product of two `BooleanFunction.fourConcatVec` vectors splits as
$(x, z_1, z_2) \cdot (\omega, u_1, u_2) = x \cdot \omega + z_1 u_1 + z_2 u_2$. -/
@[simp, grind =] lemma dotProduct_fourConcatVec {n : ℕ} (x ω : Fin n → ZMod 2)
    (z₁ z₂ u₁ u₂ : ZMod 2) :
    dotProduct (fourConcatVec x z₁ z₂) (fourConcatVec ω u₁ u₂) =
      dotProduct x ω + z₁ * u₁ + z₂ * u₂ := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.sum_univ_two, Fin.isValue,
    fourConcatVec_castAdd, fourConcatVec_natAdd_zero, fourConcatVec_natAdd_one, add_assoc]

/-- Universal quantification over $\mathbb{F}_2^{n+2}$ splits across the four coordinate fibers
$(z_1, z_2) \in \{(0, 0), (0, 1), (1, 0), (1, 1)\}$. -/
theorem forall_fourConcat_iff {n : ℕ} {P : (Fin (n + 2) → ZMod 2) → Prop} :
    (∀ z : Fin (n + 2) → ZMod 2, P z) ↔
      (∀ x : Fin n → ZMod 2, P (fourConcatVec x 0 0)) ∧
      (∀ x : Fin n → ZMod 2, P (fourConcatVec x 0 1)) ∧
      (∀ x : Fin n → ZMod 2, P (fourConcatVec x 1 0)) ∧
      (∀ x : Fin n → ZMod 2, P (fourConcatVec x 1 1)) := by
  refine ⟨fun h ↦ ⟨fun x ↦ h _, fun x ↦ h _, fun x ↦ h _, fun x ↦ h _⟩, ?_⟩
  rintro ⟨h00, h01, h10, h11⟩ z; rw [← fourConcatVec_eta z]
  rcases zmod2_eq_zero_or_one (fourConcatBit1 z) with hb₁ | hb₁ <;>
    rcases zmod2_eq_zero_or_one (fourConcatBit2 z) with hb₂ | hb₂ <;> rw [hb₁, hb₂]
  · exact h00 _
  · exact h01 _
  · exact h10 _
  · exact h11 _

/-- Summation over $\mathbb{F}_2^{n+2}$ decomposes into the sum over the four fibers
$(z_1, z_2) \in \{(0, 0), (0, 1), (1, 0), (1, 1)\}$. -/
theorem sum_univ_fourConcat {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (n + 2) → ZMod 2) → M) :
    (∑ z : Fin (n + 2) → ZMod 2, F z) =
      (∑ x : Fin n → ZMod 2, F (fourConcatVec x 0 0)) +
      (∑ x : Fin n → ZMod 2, F (fourConcatVec x 0 1)) +
      (∑ x : Fin n → ZMod 2, F (fourConcatVec x 1 0)) +
      (∑ x : Fin n → ZMod 2, F (fourConcatVec x 1 1)) := by
  rw [← (fourConcatEquiv n).sum_comp]
  simp only [fourConcatEquiv_apply, Fintype.sum_prod_type]
  calc
    (∑ x : Fin n → ZMod 2, ∑ z₁ : ZMod 2, ∑ z₂ : ZMod 2, F (fourConcatVec x z₁ z₂))
      = ∑ z₁ : ZMod 2, ∑ z₂ : ZMod 2, ∑ x : Fin n → ZMod 2, F (fourConcatVec x z₁ z₂) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (∑ x : Fin n → ZMod 2, F (fourConcatVec x 0 0)) +
        (∑ x : Fin n → ZMod 2, F (fourConcatVec x 0 1)) +
        (∑ x : Fin n → ZMod 2, F (fourConcatVec x 1 0)) +
        (∑ x : Fin n → ZMod 2, F (fourConcatVec x 1 1)) := by
        rw [sum_univ_zmod2, sum_univ_zmod2, sum_univ_zmod2]; abel

end BlockSplitting

/-! ### Canonical Vectorial and Boolean Four-Concatenation and Directional Derivatives -/

section FourConcatenation

/-- Vectorial four-concatenation $\sigma_1 \parallel \sigma_2 \parallel \sigma_3 \parallel
\sigma_4 : \mathbb{F}_2^{n+2} \to W$ of four mappings
$\sigma_1, \sigma_2, \sigma_3, \sigma_4 : \mathbb{F}_2^n \to W$, sending
$(x, 0, 0) \mapsto \sigma_1(x)$, $(x, 0, 1) \mapsto \sigma_2(x)$,
$(x, 1, 0) \mapsto \sigma_3(x)$, and $(x, 1, 1) \mapsto \sigma_4(x)$. -/
@[expose]
def vecFourConcat {n : ℕ} {W : Type*} (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W)
    (z : Fin (n + 2) → ZMod 2) : W :=
  if fourConcatBit1 z = 0 then
    if fourConcatBit2 z = 0 then σ₁ (fourConcatHead z) else σ₂ (fourConcatHead z)
  else
    if fourConcatBit2 z = 0 then σ₃ (fourConcatHead z) else σ₄ (fourConcatHead z)

lemma vecFourConcat_def {n : ℕ} {W : Type*} (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W)
    (z : Fin (n + 2) → ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ z =
      if fourConcatBit1 z = 0 then
        if fourConcatBit2 z = 0 then σ₁ (fourConcatHead z) else σ₂ (fourConcatHead z)
      else
        if fourConcatBit2 z = 0 then σ₃ (fourConcatHead z) else σ₄ (fourConcatHead z) := rfl

/-- Canonical Boolean four-concatenation $f_1 \parallel f_2 \parallel f_3 \parallel f_4 :
\mathbb{F}_2^{n+2} \to \mathbb{F}_2$ of four Boolean functions
$f_1, f_2, f_3, f_4 : \mathbb{F}_2^n \to \mathbb{F}_2$. -/
@[expose]
def fourConcat {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin (n + 2) → ZMod 2) : ZMod 2 :=
  vecFourConcat f₁ f₂ f₃ f₄ z

lemma fourConcat_def {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (z : Fin (n + 2) → ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ z = vecFourConcat f₁ f₂ f₃ f₄ z := rfl

/-- `BooleanFunction.fourConcat` coincides with `BooleanFunction.vecFourConcat` specialized to
codomain `ZMod 2`. -/
lemma fourConcat_eq_vecFourConcat {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ = vecFourConcat f₁ f₂ f₃ f₄ := rfl

@[simp, grind =] lemma vecFourConcat_fourConcatVec_zero_zero {n : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x 0 0) = σ₁ x := by simp [vecFourConcat_def]

@[simp, grind =] lemma vecFourConcat_fourConcatVec_zero_one {n : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x 0 1) = σ₂ x := by simp [vecFourConcat_def]

@[simp, grind =] lemma vecFourConcat_fourConcatVec_one_zero {n : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x 1 0) = σ₃ x := by simp [vecFourConcat_def]

@[simp, grind =] lemma vecFourConcat_fourConcatVec_one_one {n : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x 1 1) = σ₄ x := by simp [vecFourConcat_def]

@[simp, grind =] lemma fourConcat_fourConcatVec_zero_zero {n : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x 0 0) = f₁ x := by simp [fourConcat_def]

@[simp, grind =] lemma fourConcat_fourConcatVec_zero_one {n : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x 0 1) = f₂ x := by simp [fourConcat_def]

@[simp, grind =] lemma fourConcat_fourConcatVec_one_zero {n : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x 1 0) = f₃ x := by simp [fourConcat_def]

@[simp, grind =] lemma fourConcat_fourConcatVec_one_one {n : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x 1 1) = f₄ x := by simp [fourConcat_def]

/-- Multilinear expansion of `BooleanFunction.vecFourConcat` in $(z_1, z_2) \in \mathbb{F}_2^2$
over any $\mathbb{F}_2$-vector space $W$. -/
theorem vecFourConcat_fourConcatVec_eq {n : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x z₁ z₂) =
      σ₁ x + z₂ • (σ₁ x + σ₂ x) + z₁ • (σ₁ x + σ₃ x) +
        (z₁ * z₂) • (σ₁ x + σ₂ x + σ₃ x + σ₄ x) := by
  rcases zmod2_eq_zero_or_one z₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z₂ with rfl | rfl
  · simp
  · simp only [vecFourConcat_fourConcatVec_zero_one, one_smul, zero_smul, zero_mul, add_zero]
    calc σ₂ x = (σ₁ x + σ₁ x) + σ₂ x := by rw [add_self_zmod2, zero_add]
      _ = σ₁ x + (σ₁ x + σ₂ x) := by abel
  · simp only [vecFourConcat_fourConcatVec_one_zero, one_smul, zero_smul, mul_zero, add_zero]
    calc σ₃ x = (σ₁ x + σ₁ x) + σ₃ x := by rw [add_self_zmod2, zero_add]
      _ = σ₁ x + (σ₁ x + σ₃ x) := by abel
  · simp only [vecFourConcat_fourConcatVec_one_one, mul_one, one_smul]
    calc σ₄ x
        = (σ₁ x + σ₁ x) + (σ₁ x + σ₁ x) + (σ₂ x + σ₂ x) + (σ₃ x + σ₃ x) + σ₄ x := by
          simp [add_self_zmod2]
      _ = σ₁ x + (σ₁ x + σ₂ x) + (σ₁ x + σ₃ x) + (σ₁ x + σ₂ x + σ₃ x + σ₄ x) := by abel

/-- Affine-in-$(z_1, z_2)$ reduction of `BooleanFunction.vecFourConcat` when
$\sigma_4 = \sigma_1 + \sigma_2 + \sigma_3$. -/
theorem vecFourConcat_fourConcatVec_eq_of_eq_add {n : ℕ} {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] {σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W}
    (hσ₄ : σ₄ = σ₁ + σ₂ + σ₃) (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x z₁ z₂) =
      σ₁ x + z₂ • (σ₁ x + σ₂ x) + z₁ • (σ₁ x + σ₃ x) := by
  rw [vecFourConcat_fourConcatVec_eq, hσ₄, Pi.add_apply, Pi.add_apply]
  rw [add_self_zmod2 (σ₁ x + σ₂ x + σ₃ x), smul_zero, add_zero]

/-- Multilinear expansion of `BooleanFunction.fourConcat` in $(z_1, z_2) \in \mathbb{F}_2^2$. -/
theorem fourConcat_fourConcatVec_eq {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x z₁ z₂) =
      f₁ x + z₂ * (f₁ x + f₂ x) + z₁ * (f₁ x + f₃ x) +
        z₁ * z₂ * (f₁ x + f₂ x + f₃ x + f₄ x) := by
  simpa [fourConcat_def, smul_eq_mul] using vecFourConcat_fourConcatVec_eq f₁ f₂ f₃ f₄ x z₁ z₂

/-- Affine-in-$(z_1, z_2)$ reduction of `BooleanFunction.fourConcat` when
$f_4 = f_1 + f_2 + f_3$. -/
theorem fourConcat_fourConcatVec_eq_of_eq_add {n : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2} (hf₄ : f₄ = f₁ + f₂ + f₃)
    (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x z₁ z₂) =
      f₁ x + z₂ * (f₁ x + f₂ x) + z₁ * (f₁ x + f₃ x) := by
  simpa [fourConcat_def, smul_eq_mul] using
    vecFourConcat_fourConcatVec_eq_of_eq_add hf₄ x z₁ z₂

section DirectionalDerivatives
variable {n : ℕ} {W : Type*} [AddCommGroup W]

/-- First-order directional derivative of `BooleanFunction.vecFourConcat` along a horizontal
direction $(a, 0, 0)$ acts slicewise on $\sigma_1, \sigma_2, \sigma_3, \sigma_4$. -/
theorem firstDeriv_vecFourConcat_zero_zero (a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    firstDeriv (fourConcatVec a 0 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (firstDeriv a σ₁) (firstDeriv a σ₂) (firstDeriv a σ₃) (firstDeriv a σ₄) := by
  apply funext; rw [forall_fourConcat_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp [firstDeriv_apply]

/-- Second-order directional derivative of `BooleanFunction.vecFourConcat` along two horizontal
directions $(a, 0, 0)$ and $(b, 0, 0)$ acts slicewise on $\sigma_1, \sigma_2, \sigma_3,
\sigma_4$. -/
theorem secondDeriv_vecFourConcat_zero_zero (a b : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    secondDeriv (fourConcatVec a 0 0) (fourConcatVec b 0 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (secondDeriv a b σ₁) (secondDeriv a b σ₂)
        (secondDeriv a b σ₃) (secondDeriv a b σ₄) := by
  rw [secondDeriv_def, firstDeriv_vecFourConcat_zero_zero, firstDeriv_vecFourConcat_zero_zero]
  rfl

/-- First-order directional derivative of `BooleanFunction.vecFourConcat` along $(a, 0, 1)$,
pairing fibers $1 \leftrightarrow 2$ and $3 \leftrightarrow 4$. -/
theorem firstDeriv_vecFourConcat_zero_one (a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    firstDeriv (fourConcatVec a 0 1) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (fun x ↦ σ₂ (x + a) + σ₁ x) (fun x ↦ σ₁ (x + a) + σ₂ x)
        (fun x ↦ σ₄ (x + a) + σ₃ x) (fun x ↦ σ₃ (x + a) + σ₄ x) := by
  apply funext; rw [forall_fourConcat_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp [firstDeriv_apply, show (1 : ZMod 2) + 1 = 0 by decide]

/-- First-order directional derivative of `BooleanFunction.vecFourConcat` along $(a, 1, 0)$,
pairing fibers $1 \leftrightarrow 3$ and $2 \leftrightarrow 4$. -/
theorem firstDeriv_vecFourConcat_one_zero (a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    firstDeriv (fourConcatVec a 1 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (fun x ↦ σ₃ (x + a) + σ₁ x) (fun x ↦ σ₄ (x + a) + σ₂ x)
        (fun x ↦ σ₁ (x + a) + σ₃ x) (fun x ↦ σ₂ (x + a) + σ₄ x) := by
  apply funext; rw [forall_fourConcat_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp [firstDeriv_apply, show (1 : ZMod 2) + 1 = 0 by decide]

/-- First-order directional derivative of `BooleanFunction.vecFourConcat` along $(a, 1, 1)$,
pairing fibers $1 \leftrightarrow 4$ and $2 \leftrightarrow 3$. -/
theorem firstDeriv_vecFourConcat_one_one (a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    firstDeriv (fourConcatVec a 1 1) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (fun x ↦ σ₄ (x + a) + σ₁ x) (fun x ↦ σ₃ (x + a) + σ₂ x)
        (fun x ↦ σ₂ (x + a) + σ₃ x) (fun x ↦ σ₁ (x + a) + σ₄ x) := by
  apply funext; rw [forall_fourConcat_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp [firstDeriv_apply, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Mixed second-order directional derivative of `BooleanFunction.vecFourConcat` along $(v, 0, 0)$
and $(a, 0, 1)$. -/
theorem secondDeriv_vecFourConcat_zero_zero_zero_one (v a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 0 1) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (fun x ↦ firstDeriv v σ₂ (x + a) + firstDeriv v σ₁ x)
        (fun x ↦ firstDeriv v σ₁ (x + a) + firstDeriv v σ₂ x)
        (fun x ↦ firstDeriv v σ₄ (x + a) + firstDeriv v σ₃ x)
        (fun x ↦ firstDeriv v σ₃ (x + a) + firstDeriv v σ₄ x) := by
  rw [secondDeriv_comm, secondDeriv_def, firstDeriv_vecFourConcat_zero_zero,
    firstDeriv_vecFourConcat_zero_one]

/-- Mixed second-order directional derivative of `BooleanFunction.vecFourConcat` along $(v, 0, 0)$
and $(a, 1, 0)$. -/
theorem secondDeriv_vecFourConcat_zero_zero_one_zero (v a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 1 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (fun x ↦ firstDeriv v σ₃ (x + a) + firstDeriv v σ₁ x)
        (fun x ↦ firstDeriv v σ₄ (x + a) + firstDeriv v σ₂ x)
        (fun x ↦ firstDeriv v σ₁ (x + a) + firstDeriv v σ₃ x)
        (fun x ↦ firstDeriv v σ₂ (x + a) + firstDeriv v σ₄ x) := by
  rw [secondDeriv_comm, secondDeriv_def, firstDeriv_vecFourConcat_zero_zero,
    firstDeriv_vecFourConcat_one_zero]

/-- Mixed second-order directional derivative of `BooleanFunction.vecFourConcat` along $(v, 0, 0)$
and $(a, 1, 1)$. -/
theorem secondDeriv_vecFourConcat_zero_zero_one_one (v a : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 1 1) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat (fun x ↦ firstDeriv v σ₄ (x + a) + firstDeriv v σ₁ x)
        (fun x ↦ firstDeriv v σ₃ (x + a) + firstDeriv v σ₂ x)
        (fun x ↦ firstDeriv v σ₂ (x + a) + firstDeriv v σ₃ x)
        (fun x ↦ firstDeriv v σ₁ (x + a) + firstDeriv v σ₄ x) := by
  rw [secondDeriv_comm, secondDeriv_def, firstDeriv_vecFourConcat_zero_zero,
    firstDeriv_vecFourConcat_one_one]

/-- Mixed transversal second-order directional derivative of `BooleanFunction.vecFourConcat` along
$(a, 0, 1)$ and $(b, 1, 0)$ across all four fibers. -/
theorem secondDeriv_vecFourConcat_zero_one_one_zero (a b : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) :
    secondDeriv (fourConcatVec a 0 1) (fourConcatVec b 1 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄) =
      vecFourConcat
        (fun x ↦ σ₁ x + σ₂ (x + a) + σ₃ (x + b) + σ₄ (x + a + b))
        (fun x ↦ σ₁ (x + a) + σ₂ x + σ₃ (x + a + b) + σ₄ (x + b))
        (fun x ↦ σ₁ (x + b) + σ₂ (x + a + b) + σ₃ x + σ₄ (x + a))
        (fun x ↦ σ₁ (x + a + b) + σ₂ (x + b) + σ₃ (x + a) + σ₄ x) := by
  apply funext; rw [forall_fourConcat_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
  · simp only [secondDeriv_apply, add_fourConcatVec, zero_add, add_zero,
      show (1 : ZMod 2) + 1 = 0 by decide,
      vecFourConcat_fourConcatVec_zero_zero, vecFourConcat_fourConcatVec_zero_one,
      vecFourConcat_fourConcatVec_one_zero, vecFourConcat_fourConcatVec_one_one,
      add_right_comm x b a]
    abel

/-- Pointwise evaluation of $D_{(a, 0, 1)} D_{(b, 1, 0)}(\sigma_1 \parallel \sigma_2 \parallel
\sigma_3 \parallel \sigma_4)$ at $(x, z_1, z_2) \in \mathbb{F}_2^n \times \mathbb{F}_2^2$. -/
theorem secondDeriv_vecFourConcat_zero_one_one_zero_apply (a b : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    secondDeriv (fourConcatVec a 0 1) (fourConcatVec b 1 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄)
        (fourConcatVec x z₁ z₂) =
      σ₁ (x + z₂ • a + z₁ • b) + σ₂ (x + z₂ • a + z₁ • b + a) +
        σ₃ (x + z₂ • a + z₁ • b + b) + σ₄ (x + z₂ • a + z₁ • b + a + b) := by
  rw [secondDeriv_vecFourConcat_zero_one_one_zero]
  rcases zmod2_eq_zero_or_one z₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one z₂ with rfl | rfl
  · simp
  · simp only [vecFourConcat_fourConcatVec_zero_one, one_smul, zero_smul, add_zero]
    rw [add_assoc x a a, add_self_zmod2, add_zero]
  · simp only [vecFourConcat_fourConcatVec_one_zero, one_smul, zero_smul, add_zero]
    rw [add_assoc x b b, add_self_zmod2, add_zero, add_right_comm x b a,
      add_assoc (x + a) b b, add_self_zmod2, add_zero]
  · simp only [vecFourConcat_fourConcatVec_one_one, one_smul]
    have h1 : x + a + b + a = x + b := by
      rw [show x + a + b + a = x + b + (a + a) by abel, add_self_zmod2, add_zero]
    have h2 : x + a + b + b = x + a := by rw [add_assoc (x + a) b b, add_self_zmod2, add_zero]
    have h3 : x + b + b = x := by rw [add_assoc x b b, add_self_zmod2, add_zero]
    rw [h1, h2, h3]

/-- At $(x, 0, 0)$, $D_{(a, 0, 1)} D_{(b, 1, 0)}(\sigma_1 \parallel \sigma_2 \parallel \sigma_3
\parallel \sigma_4)$ equals $\sigma_1(x) + \sigma_2(x + a) + \sigma_3(x + b) +
\sigma_4(x + a + b)$. -/
theorem secondDeriv_vecFourConcat_zero_one_one_zero_zero_zero (a b : Fin n → ZMod 2)
    (σ₁ σ₂ σ₃ σ₄ : (Fin n → ZMod 2) → W) (x : Fin n → ZMod 2) :
    secondDeriv (fourConcatVec a 0 1) (fourConcatVec b 1 0) (vecFourConcat σ₁ σ₂ σ₃ σ₄)
        (fourConcatVec x 0 0) =
      σ₁ x + σ₂ (x + a) + σ₃ (x + b) + σ₄ (x + a + b) := by
  rw [secondDeriv_vecFourConcat_zero_one_one_zero, vecFourConcat_fourConcatVec_zero_zero]

end DirectionalDerivatives

section BooleanDirectionalDerivatives
variable {n : ℕ}

/-- Horizontal first-order directional derivative of `BooleanFunction.fourConcat`. -/
theorem firstDeriv_fourConcat_zero_zero (a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv (fourConcatVec a 0 0) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (firstDeriv a f₁) (firstDeriv a f₂) (firstDeriv a f₃) (firstDeriv a f₄) :=
  firstDeriv_vecFourConcat_zero_zero a f₁ f₂ f₃ f₄

/-- Horizontal second-order directional derivative of `BooleanFunction.fourConcat`. -/
theorem secondDeriv_fourConcat_zero_zero (a b : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (fourConcatVec a 0 0) (fourConcatVec b 0 0) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (secondDeriv a b f₁) (secondDeriv a b f₂)
        (secondDeriv a b f₃) (secondDeriv a b f₄) :=
  secondDeriv_vecFourConcat_zero_zero a b f₁ f₂ f₃ f₄

/-- First-order directional derivative of `BooleanFunction.fourConcat` along $(a, 0, 1)$. -/
theorem firstDeriv_fourConcat_zero_one (a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv (fourConcatVec a 0 1) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (fun x ↦ f₂ (x + a) + f₁ x) (fun x ↦ f₁ (x + a) + f₂ x)
        (fun x ↦ f₄ (x + a) + f₃ x) (fun x ↦ f₃ (x + a) + f₄ x) :=
  firstDeriv_vecFourConcat_zero_one a f₁ f₂ f₃ f₄

/-- First-order directional derivative of `BooleanFunction.fourConcat` along $(a, 1, 0)$. -/
theorem firstDeriv_fourConcat_one_zero (a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv (fourConcatVec a 1 0) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (fun x ↦ f₃ (x + a) + f₁ x) (fun x ↦ f₄ (x + a) + f₂ x)
        (fun x ↦ f₁ (x + a) + f₃ x) (fun x ↦ f₂ (x + a) + f₄ x) :=
  firstDeriv_vecFourConcat_one_zero a f₁ f₂ f₃ f₄

/-- First-order directional derivative of `BooleanFunction.fourConcat` along $(a, 1, 1)$. -/
theorem firstDeriv_fourConcat_one_one (a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    firstDeriv (fourConcatVec a 1 1) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (fun x ↦ f₄ (x + a) + f₁ x) (fun x ↦ f₃ (x + a) + f₂ x)
        (fun x ↦ f₂ (x + a) + f₃ x) (fun x ↦ f₁ (x + a) + f₄ x) :=
  firstDeriv_vecFourConcat_one_one a f₁ f₂ f₃ f₄

/-- Mixed second-order directional derivative of `BooleanFunction.fourConcat` along $(v, 0, 0)$ and
$(a, 0, 1)$. -/
theorem secondDeriv_fourConcat_zero_zero_zero_one (v a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 0 1) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (fun x ↦ firstDeriv v f₂ (x + a) + firstDeriv v f₁ x)
        (fun x ↦ firstDeriv v f₁ (x + a) + firstDeriv v f₂ x)
        (fun x ↦ firstDeriv v f₄ (x + a) + firstDeriv v f₃ x)
        (fun x ↦ firstDeriv v f₃ (x + a) + firstDeriv v f₄ x) :=
  secondDeriv_vecFourConcat_zero_zero_zero_one v a f₁ f₂ f₃ f₄

/-- Mixed second-order directional derivative of `BooleanFunction.fourConcat` along $(v, 0, 0)$ and
$(a, 1, 0)$. -/
theorem secondDeriv_fourConcat_zero_zero_one_zero (v a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 1 0) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (fun x ↦ firstDeriv v f₃ (x + a) + firstDeriv v f₁ x)
        (fun x ↦ firstDeriv v f₄ (x + a) + firstDeriv v f₂ x)
        (fun x ↦ firstDeriv v f₁ (x + a) + firstDeriv v f₃ x)
        (fun x ↦ firstDeriv v f₂ (x + a) + firstDeriv v f₄ x) :=
  secondDeriv_vecFourConcat_zero_zero_one_zero v a f₁ f₂ f₃ f₄

/-- Mixed second-order directional derivative of `BooleanFunction.fourConcat` along $(v, 0, 0)$ and
$(a, 1, 1)$. -/
theorem secondDeriv_fourConcat_zero_zero_one_one (v a : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) :
    secondDeriv (fourConcatVec v 0 0) (fourConcatVec a 1 1) (fourConcat f₁ f₂ f₃ f₄) =
      fourConcat (fun x ↦ firstDeriv v f₄ (x + a) + firstDeriv v f₁ x)
        (fun x ↦ firstDeriv v f₃ (x + a) + firstDeriv v f₂ x)
        (fun x ↦ firstDeriv v f₂ (x + a) + firstDeriv v f₃ x)
        (fun x ↦ firstDeriv v f₁ (x + a) + firstDeriv v f₄ x) :=
  secondDeriv_vecFourConcat_zero_zero_one_one v a f₁ f₂ f₃ f₄

/-- Pointwise evaluation of $D_{(a, 0, 1)} D_{(b, 1, 0)}(f_1 \parallel f_2 \parallel f_3 \parallel
f_4)$ at $(x, z_1, z_2) \in \mathbb{F}_2^n \times \mathbb{F}_2^2$. -/
theorem secondDeriv_fourConcat_zero_one_one_zero_apply (a b : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) (z₁ z₂ : ZMod 2) :
    secondDeriv (fourConcatVec a 0 1) (fourConcatVec b 1 0) (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatVec x z₁ z₂) =
      f₁ (x + z₂ • a + z₁ • b) + f₂ (x + z₂ • a + z₁ • b + a) +
        f₃ (x + z₂ • a + z₁ • b + b) + f₄ (x + z₂ • a + z₁ • b + a + b) :=
  secondDeriv_vecFourConcat_zero_one_one_zero_apply a b f₁ f₂ f₃ f₄ x z₁ z₂

/-- Evaluation of $D_{(a, 0, 1)} D_{(b, 1, 0)}(f_1 \parallel f_2 \parallel f_3 \parallel f_4)$ at
$(x, 0, 0)$. -/
theorem secondDeriv_fourConcat_zero_one_one_zero_zero_zero (a b : Fin n → ZMod 2)
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    secondDeriv (fourConcatVec a 0 1) (fourConcatVec b 1 0) (fourConcat f₁ f₂ f₃ f₄)
        (fourConcatVec x 0 0) =
      f₁ x + f₂ (x + a) + f₃ (x + b) + f₄ (x + a + b) :=
  secondDeriv_vecFourConcat_zero_one_one_zero_zero_zero a b f₁ f₂ f₃ f₄ x
end BooleanDirectionalDerivatives

end FourConcatenation

/-! ### Even-Dimension Four-Concatenation Wrappers on $\mathbb{F}_2^{2(m+1)}$ -/

section EvenFourConcatenation

private def evenSuccVecEquiv (m : ℕ) :
    (Fin (2 * m + 2) → ZMod 2) ≃ (Fin (2 * (m + 1)) → ZMod 2) where
  toFun z i := z (Fin.cast (by omega) i)
  invFun z i := z (Fin.cast (by omega) i)
  left_inv z := by ext i; simp
  right_inv z := by ext i; simp

/-- Even-dimension block vector constructor
$\mathbb{F}_2^{2m} \times \mathbb{F}_2 \times \mathbb{F}_2 \to \mathbb{F}_2^{2(m+1)}$. -/
@[expose]
def evenFourConcatVec {m : ℕ} (x : Fin (2 * m) → ZMod 2) (z₁ z₂ : ZMod 2) :
    Fin (2 * (m + 1)) → ZMod 2 :=
  fun i ↦ fourConcatVec x z₁ z₂ (Fin.cast (by omega) i)

lemma evenFourConcatVec_def {m : ℕ} (x : Fin (2 * m) → ZMod 2) (z₁ z₂ : ZMod 2) :
    evenFourConcatVec x z₁ z₂ = fun i ↦ fourConcatVec x z₁ z₂ (Fin.cast (by omega) i) := rfl

/-- Even-dimension vectorial four-concatenation
$\sigma_1 \parallel \sigma_2 \parallel \sigma_3 \parallel \sigma_4 : \mathbb{F}_2^{2(m+1)} \to
W$. -/
@[expose]
def evenVecFourConcat {m : ℕ} {W : Type*} (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W)
    (z : Fin (2 * (m + 1)) → ZMod 2) : W :=
  vecFourConcat σ₁ σ₂ σ₃ σ₄ (fun i ↦ z (Fin.cast (by omega) i))

lemma evenVecFourConcat_def {m : ℕ} {W : Type*} (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W)
    (z : Fin (2 * (m + 1)) → ZMod 2) :
    evenVecFourConcat σ₁ σ₂ σ₃ σ₄ z =
      vecFourConcat σ₁ σ₂ σ₃ σ₄ (fun i ↦ z (Fin.cast (by omega) i)) := rfl

/-- Even-dimension Boolean four-concatenation
$f_1 \parallel f_2 \parallel f_3 \parallel f_4 : \mathbb{F}_2^{2(m+1)} \to \mathbb{F}_2$. -/
@[expose]
def evenFourConcat {m : ℕ} (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (z : Fin (2 * (m + 1)) → ZMod 2) : ZMod 2 :=
  evenVecFourConcat f₁ f₂ f₃ f₄ z

lemma evenFourConcat_def {m : ℕ} (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (z : Fin (2 * (m + 1)) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ z = evenVecFourConcat f₁ f₂ f₃ f₄ z := rfl

/-- `BooleanFunction.evenFourConcat` coincides with `BooleanFunction.evenVecFourConcat` specialized
to codomain `ZMod 2`. -/
lemma evenFourConcat_eq_evenVecFourConcat {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ = evenVecFourConcat f₁ f₂ f₃ f₄ := rfl

lemma evenVecFourConcat_evenFourConcatVec {m : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W) (x : Fin (2 * m) → ZMod 2) (z₁ z₂ : ZMod 2) :
    evenVecFourConcat σ₁ σ₂ σ₃ σ₄ (evenFourConcatVec x z₁ z₂) =
      vecFourConcat σ₁ σ₂ σ₃ σ₄ (fourConcatVec x z₁ z₂) := rfl

lemma evenFourConcat_evenFourConcatVec {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) (x : Fin (2 * m) → ZMod 2)
    (z₁ z₂ : ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ (evenFourConcatVec x z₁ z₂) =
      fourConcat f₁ f₂ f₃ f₄ (fourConcatVec x z₁ z₂) := rfl

@[simp, grind =] lemma evenVecFourConcat_evenFourConcatVec_zero_zero {m : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W) (x : Fin (2 * m) → ZMod 2) :
    evenVecFourConcat σ₁ σ₂ σ₃ σ₄ (evenFourConcatVec x 0 0) = σ₁ x :=
  vecFourConcat_fourConcatVec_zero_zero σ₁ σ₂ σ₃ σ₄ x

@[simp, grind =] lemma evenVecFourConcat_evenFourConcatVec_zero_one {m : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W) (x : Fin (2 * m) → ZMod 2) :
    evenVecFourConcat σ₁ σ₂ σ₃ σ₄ (evenFourConcatVec x 0 1) = σ₂ x :=
  vecFourConcat_fourConcatVec_zero_one σ₁ σ₂ σ₃ σ₄ x

@[simp, grind =] lemma evenVecFourConcat_evenFourConcatVec_one_zero {m : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W) (x : Fin (2 * m) → ZMod 2) :
    evenVecFourConcat σ₁ σ₂ σ₃ σ₄ (evenFourConcatVec x 1 0) = σ₃ x :=
  vecFourConcat_fourConcatVec_one_zero σ₁ σ₂ σ₃ σ₄ x

@[simp, grind =] lemma evenVecFourConcat_evenFourConcatVec_one_one {m : ℕ} {W : Type*}
    (σ₁ σ₂ σ₃ σ₄ : (Fin (2 * m) → ZMod 2) → W) (x : Fin (2 * m) → ZMod 2) :
    evenVecFourConcat σ₁ σ₂ σ₃ σ₄ (evenFourConcatVec x 1 1) = σ₄ x :=
  vecFourConcat_fourConcatVec_one_one σ₁ σ₂ σ₃ σ₄ x

@[simp, grind =] lemma evenFourConcat_evenFourConcatVec_zero_zero {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) (x : Fin (2 * m) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ (evenFourConcatVec x 0 0) = f₁ x :=
  fourConcat_fourConcatVec_zero_zero f₁ f₂ f₃ f₄ x

@[simp, grind =] lemma evenFourConcat_evenFourConcatVec_zero_one {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) (x : Fin (2 * m) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ (evenFourConcatVec x 0 1) = f₂ x :=
  fourConcat_fourConcatVec_zero_one f₁ f₂ f₃ f₄ x

@[simp, grind =] lemma evenFourConcat_evenFourConcatVec_one_zero {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) (x : Fin (2 * m) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ (evenFourConcatVec x 1 0) = f₃ x :=
  fourConcat_fourConcatVec_one_zero f₁ f₂ f₃ f₄ x

@[simp, grind =] lemma evenFourConcat_evenFourConcatVec_one_one {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) (x : Fin (2 * m) → ZMod 2) :
    evenFourConcat f₁ f₂ f₃ f₄ (evenFourConcatVec x 1 1) = f₄ x :=
  fourConcat_fourConcatVec_one_one f₁ f₂ f₃ f₄ x

@[simp, grind =] lemma evenFourConcatVec_inj {m : ℕ} {x x' : Fin (2 * m) → ZMod 2}
    {z₁ z₁' z₂ z₂' : ZMod 2} :
    evenFourConcatVec x z₁ z₂ = evenFourConcatVec x' z₁' z₂' ↔
      x = x' ∧ z₁ = z₁' ∧ z₂ = z₂' := by
  change evenSuccVecEquiv m (fourConcatVec x z₁ z₂) =
      evenSuccVecEquiv m (fourConcatVec x' z₁' z₂') ↔ _
  rw [(evenSuccVecEquiv m).injective.eq_iff, fourConcatVec_inj]

@[simp, grind =] lemma evenFourConcatVec_zero {m : ℕ} :
    evenFourConcatVec (0 : Fin (2 * m) → ZMod 2) 0 0 = 0 := by ext i; simp [evenFourConcatVec_def]

lemma evenFourConcatVec_add {m : ℕ} (x x' : Fin (2 * m) → ZMod 2) (z₁ z₁' z₂ z₂' : ZMod 2) :
    evenFourConcatVec (x + x') (z₁ + z₁') (z₂ + z₂') =
      evenFourConcatVec x z₁ z₂ + evenFourConcatVec x' z₁' z₂' := by
  ext i; simp [evenFourConcatVec_def, fourConcatVec_add]

@[simp, grind =] lemma add_evenFourConcatVec {m : ℕ} (x x' : Fin (2 * m) → ZMod 2)
    (z₁ z₁' z₂ z₂' : ZMod 2) :
    evenFourConcatVec x z₁ z₂ + evenFourConcatVec x' z₁' z₂' =
      evenFourConcatVec (x + x') (z₁ + z₁') (z₂ + z₂') :=
  (evenFourConcatVec_add x x' z₁ z₁' z₂ z₂').symm

/-- Standard dot product of two `BooleanFunction.evenFourConcatVec` vectors splits as
$(x, z_1, z_2) \cdot (\omega, u_1, u_2) = x \cdot \omega + z_1 u_1 + z_2 u_2$. -/
@[simp, grind =] lemma dotProduct_evenFourConcatVec {m : ℕ} (x ω : Fin (2 * m) → ZMod 2)
    (z₁ z₂ u₁ u₂ : ZMod 2) :
    dotProduct (evenFourConcatVec x z₁ z₂) (evenFourConcatVec ω u₁ u₂) =
      dotProduct x ω + z₁ * u₁ + z₂ * u₂ := by
  have heq : dotProduct (evenFourConcatVec x z₁ z₂) (evenFourConcatVec ω u₁ u₂) =
      dotProduct (fourConcatVec x z₁ z₂) (fourConcatVec ω u₁ u₂) :=
    Fintype.sum_equiv (finCongr (by omega : 2 * (m + 1) = 2 * m + 2)) _ _ fun _ ↦ rfl
  rw [heq, dotProduct_fourConcatVec]

/-- Universal quantification over $\mathbb{F}_2^{2(m+1)}$ splits across the four coordinate fibers
of `BooleanFunction.evenFourConcatVec`. -/
theorem forall_evenFourConcat_iff {m : ℕ} {P : (Fin (2 * (m + 1)) → ZMod 2) → Prop} :
    (∀ z : Fin (2 * (m + 1)) → ZMod 2, P z) ↔
      (∀ x : Fin (2 * m) → ZMod 2, P (evenFourConcatVec x 0 0)) ∧
      (∀ x : Fin (2 * m) → ZMod 2, P (evenFourConcatVec x 0 1)) ∧
      (∀ x : Fin (2 * m) → ZMod 2, P (evenFourConcatVec x 1 0)) ∧
      (∀ x : Fin (2 * m) → ZMod 2, P (evenFourConcatVec x 1 1)) := by
  rw [← (evenSuccVecEquiv m).forall_congr_right]; exact forall_fourConcat_iff

/-- Summation over $\mathbb{F}_2^{2(m+1)}$ decomposes into the sum over the four fibers of
`BooleanFunction.evenFourConcatVec`. -/
theorem sum_univ_evenFourConcat {m : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (2 * (m + 1)) → ZMod 2) → M) :
    (∑ z : Fin (2 * (m + 1)) → ZMod 2, F z) =
      (∑ x : Fin (2 * m) → ZMod 2, F (evenFourConcatVec x 0 0)) +
      (∑ x : Fin (2 * m) → ZMod 2, F (evenFourConcatVec x 0 1)) +
      (∑ x : Fin (2 * m) → ZMod 2, F (evenFourConcatVec x 1 0)) +
      (∑ x : Fin (2 * m) → ZMod 2, F (evenFourConcatVec x 1 1)) := by
  rw [← (evenSuccVecEquiv m).sum_comp]
  exact sum_univ_fourConcat (fun z ↦ F (evenSuccVecEquiv m z))

end EvenFourConcatenation

/-! ### Walsh–Hadamard Spectrum and Hodžić–Pasalic–Wei Dual-Bent Criterion -/

section WalshAndDualBent

private lemma sum_zmod2SignInt_add_const {n : ℕ} (g : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → ZMod 2) (c : ZMod 2) :
    (∑ x : Fin n → ZMod 2, zmod2SignInt (g x + (dotProduct ω x + c))) =
      zmod2SignInt c * walshHadamardInt g ω := by
  rw [walshHadamardInt_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show g x + (dotProduct ω x + c) = c + (g x + dotProduct ω x) by ring, zmod2SignInt_add]

/-- Unnormalized integer Walsh–Hadamard transform of `BooleanFunction.fourConcat`:
$W_{f_1 \parallel f_2 \parallel f_3 \parallel f_4}(\omega, u_1, u_2) =
W_{f_1}(\omega) + (-1)^{u_2} W_{f_2}(\omega) + (-1)^{u_1} W_{f_3}(\omega) +
(-1)^{u_1 + u_2} W_{f_4}(\omega)$. -/
theorem walshHadamardInt_fourConcat {n : ℕ} (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → ZMod 2) (u₁ u₂ : ZMod 2) :
    walshHadamardInt (fourConcat f₁ f₂ f₃ f₄) (fourConcatVec ω u₁ u₂) =
      walshHadamardInt f₁ ω + zmod2SignInt u₂ * walshHadamardInt f₂ ω +
        zmod2SignInt u₁ * walshHadamardInt f₃ ω +
        zmod2SignInt (u₁ + u₂) * walshHadamardInt f₄ ω := by
  rw [walshHadamardInt_def, sum_univ_fourConcat]
  simp only [fourConcat_fourConcatVec_zero_zero, fourConcat_fourConcatVec_zero_one,
    fourConcat_fourConcatVec_one_zero, fourConcat_fourConcatVec_one_one, dotProduct_fourConcatVec,
    mul_zero, mul_one, add_zero, add_assoc]
  rw [← walshHadamardInt_def f₁ ω, sum_zmod2SignInt_add_const f₂ ω u₂,
    sum_zmod2SignInt_add_const f₃ ω u₁, sum_zmod2SignInt_add_const f₄ ω (u₁ + u₂)]

/-- Bridge identifying the integer Walsh–Hadamard transform of `BooleanFunction.evenFourConcat` at
`BooleanFunction.evenFourConcatVec` with that of `BooleanFunction.fourConcat` at
`BooleanFunction.fourConcatVec`. -/
lemma walshHadamardInt_evenFourConcat_eq_fourConcat {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (ω : Fin (2 * m) → ZMod 2) (u₁ u₂ : ZMod 2) :
    walshHadamardInt (evenFourConcat f₁ f₂ f₃ f₄) (evenFourConcatVec ω u₁ u₂) =
      walshHadamardInt (fourConcat f₁ f₂ f₃ f₄) (fourConcatVec ω u₁ u₂) := by
  rw [walshHadamardInt_def, walshHadamardInt_def, ← (evenSuccVecEquiv m).sum_comp]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← fourConcatVec_eta z]
  change zmod2SignInt (evenFourConcat f₁ f₂ f₃ f₄
      (evenFourConcatVec (fourConcatHead z) (fourConcatBit1 z) (fourConcatBit2 z)) +
    dotProduct (evenFourConcatVec ω u₁ u₂)
      (evenFourConcatVec (fourConcatHead z) (fourConcatBit1 z) (fourConcatBit2 z))) = _
  rw [evenFourConcat_evenFourConcatVec, dotProduct_evenFourConcatVec, dotProduct_fourConcatVec]

/-- Unnormalized integer Walsh–Hadamard transform of `BooleanFunction.evenFourConcat` on
$\mathbb{F}_2^{2(m+1)}$. -/
theorem walshHadamardInt_evenFourConcat {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2)
    (ω : Fin (2 * m) → ZMod 2) (u₁ u₂ : ZMod 2) :
    walshHadamardInt (evenFourConcat f₁ f₂ f₃ f₄) (evenFourConcatVec ω u₁ u₂) =
      walshHadamardInt f₁ ω + zmod2SignInt u₂ * walshHadamardInt f₂ ω +
        zmod2SignInt u₁ * walshHadamardInt f₃ ω +
        zmod2SignInt (u₁ + u₂) * walshHadamardInt f₄ ω := by
  rw [walshHadamardInt_evenFourConcat_eq_fourConcat, walshHadamardInt_fourConcat]

/-- Bentness of `BooleanFunction.evenFourConcat` on $\mathbb{F}_2^{2(m+1)}$ is equivalent to
bentness of `BooleanFunction.fourConcat` on $\mathbb{F}_2^{2m+2}$. -/
theorem isBentZMod2_evenFourConcat_iff_isBentZMod2_fourConcat {m : ℕ}
    (f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2) :
    IsBentZMod2 (evenFourConcat f₁ f₂ f₃ f₄) ↔ IsBentZMod2 (fourConcat f₁ f₂ f₃ f₄) := by
  rw [isBentZMod2_iff, isBentZMod2_iff, forall_evenFourConcat_iff, forall_fourConcat_iff]
  have hpow : (2 : ℤ) ^ (2 * (m + 1)) = (2 : ℤ) ^ (2 * m + 2) := by ring
  simp_rw [walshHadamardInt_evenFourConcat_eq_fourConcat, hpow]

private lemma sign_sum_four_sq_eq_four_iff (z₁ z₂ z₃ z₄ : ZMod 2) :
    (zmod2SignInt z₁ + zmod2SignInt z₂ + zmod2SignInt z₃ + zmod2SignInt z₄) ^ 2 = 4 ↔
      z₁ + z₂ + z₃ + z₄ = 1 := by
  revert z₁ z₂ z₃ z₄; decide

private lemma sign_sum_four_eq_two_mul_of_sum_eq_one {z₁ z₂ z₃ z₄ : ZMod 2}
    (h : z₁ + z₂ + z₃ + z₄ = 1) :
    zmod2SignInt z₁ + zmod2SignInt z₂ + zmod2SignInt z₃ + zmod2SignInt z₄ =
      2 * zmod2SignInt (z₁ * z₂ + z₁ * z₃ + z₂ * z₃) := by
  revert z₁ z₂ z₃ z₄ h; decide

private lemma dual_parity_cancel (b₁ b₂ b₃ b₄ u₁ u₂ : ZMod 2) :
    b₁ + (b₂ + u₂) + (b₃ + u₁) + (b₄ + (u₁ + u₂)) = b₁ + b₂ + b₃ + b₄ := by
  calc b₁ + (b₂ + u₂) + (b₃ + u₁) + (b₄ + (u₁ + u₂))
      = (b₁ + b₂ + b₃ + b₄) + (u₁ + u₁) + (u₂ + u₂) := by abel
    _ = b₁ + b₂ + b₃ + b₄ := by rw [add_self_zmod2, add_self_zmod2, add_zero, add_zero]

private lemma walshHadamardInt_fourConcat_eq_two_pow_mul_sum {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁ : IsBentZMod2 f₁) (hf₂ : IsBentZMod2 f₂)
    (hf₃ : IsBentZMod2 f₃) (hf₄ : IsBentZMod2 f₄)
    (ω : Fin (2 * m) → ZMod 2) (u₁ u₂ : ZMod 2) :
    walshHadamardInt (fourConcat f₁ f₂ f₃ f₄) (fourConcatVec ω u₁ u₂) =
      (2 : ℤ) ^ m *
        (zmod2SignInt (bentDualZMod2 f₁ ω) +
          zmod2SignInt (bentDualZMod2 f₂ ω + u₂) +
          zmod2SignInt (bentDualZMod2 f₃ ω + u₁) +
          zmod2SignInt (bentDualZMod2 f₄ ω + (u₁ + u₂))) := by
  rw [walshHadamardInt_fourConcat,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf₁ ω,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf₂ ω,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf₃ ω,
    walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hf₄ ω,
    zmod2SignInt_add (bentDualZMod2 f₂ ω) u₂,
    zmod2SignInt_add (bentDualZMod2 f₃ ω) u₁,
    zmod2SignInt_add (bentDualZMod2 f₄ ω) (u₁ + u₂)]
  ring

/-- Hodžić–Pasalic–Wei dual-bent criterion for `BooleanFunction.fourConcat`: for bent Boolean
functions $f_1, f_2, f_3, f_4 : \mathbb{F}_2^{2m} \to \mathbb{F}_2$, the four-concatenation
$f_1 \parallel f_2 \parallel f_3 \parallel f_4$ is bent on $\mathbb{F}_2^{2m+2}$ if and only if
$f_1^*(\omega) + f_2^*(\omega) + f_3^*(\omega) + f_4^*(\omega) = 1$ for every
$\omega \in \mathbb{F}_2^{2m}$. -/
theorem isBentZMod2_fourConcat_iff {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁ : IsBentZMod2 f₁) (hf₂ : IsBentZMod2 f₂)
    (hf₃ : IsBentZMod2 f₃) (hf₄ : IsBentZMod2 f₄) :
    IsBentZMod2 (fourConcat f₁ f₂ f₃ f₄) ↔
      ∀ ω : Fin (2 * m) → ZMod 2,
        bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω +
          bentDualZMod2 f₃ ω + bentDualZMod2 f₄ ω = 1 := by
  have hpt : ∀ (ω : Fin (2 * m) → ZMod 2) (u₁ u₂ : ZMod 2),
      (walshHadamardInt (fourConcat f₁ f₂ f₃ f₄) (fourConcatVec ω u₁ u₂)) ^ 2 =
        (2 : ℤ) ^ (2 * m + 2) ↔
      bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω +
        bentDualZMod2 f₃ ω + bentDualZMod2 f₄ ω = 1 := by
    intro ω u₁ u₂
    rw [walshHadamardInt_fourConcat_eq_two_pow_mul_sum hf₁ hf₂ hf₃ hf₄ ω u₁ u₂, mul_pow,
      show ((2 : ℤ) ^ m) ^ 2 = (2 : ℤ) ^ (2 * m) by rw [← pow_mul, mul_comm],
      show (2 : ℤ) ^ (2 * m + 2) = (2 : ℤ) ^ (2 * m) * 4 by rw [pow_add]; ring,
      mul_right_inj' (by positivity : (2 : ℤ) ^ (2 * m) ≠ 0),
      sign_sum_four_sq_eq_four_iff, dual_parity_cancel]
  rw [isBentZMod2_iff, forall_fourConcat_iff]; simp_rw [hpt]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, h, h⟩⟩

/-- Hodžić–Pasalic–Wei dual-bent criterion for `BooleanFunction.evenFourConcat` on
$\mathbb{F}_2^{2(m+1)}$. -/
theorem isBentZMod2_evenFourConcat_iff {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁ : IsBentZMod2 f₁) (hf₂ : IsBentZMod2 f₂)
    (hf₃ : IsBentZMod2 f₃) (hf₄ : IsBentZMod2 f₄) :
    IsBentZMod2 (evenFourConcat f₁ f₂ f₃ f₄) ↔
      ∀ ω : Fin (2 * m) → ZMod 2,
        bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω +
          bentDualZMod2 f₃ ω + bentDualZMod2 f₄ ω = 1 :=
  (isBentZMod2_evenFourConcat_iff_isBentZMod2_fourConcat f₁ f₂ f₃ f₄).trans
    (isBentZMod2_fourConcat_iff hf₁ hf₂ hf₃ hf₄)

/-- Explicit formula for the bent dual of `BooleanFunction.evenFourConcat` when four bent Boolean
functions $f_1, f_2, f_3, f_4 : \mathbb{F}_2^{2m} \to \mathbb{F}_2$ satisfy
$f_1^* + f_2^* + f_3^* + f_4^* = 1$:
$(f_1 \parallel f_2 \parallel f_3 \parallel f_4)^*(\omega, u_1, u_2) =
f_1^*(\omega) f_2^*(\omega) + f_1^*(\omega) f_3^*(\omega) + f_2^*(\omega) f_3^*(\omega) +
u_1 (f_1^*(\omega) + f_2^*(\omega)) + u_2 (f_1^*(\omega) + f_3^*(\omega)) + u_1 u_2$. -/
theorem bentDualZMod2_evenFourConcat_evenFourConcatVec {m : ℕ}
    {f₁ f₂ f₃ f₄ : (Fin (2 * m) → ZMod 2) → ZMod 2}
    (hf₁ : IsBentZMod2 f₁) (hf₂ : IsBentZMod2 f₂)
    (hf₃ : IsBentZMod2 f₃) (hf₄ : IsBentZMod2 f₄)
    (hdual : ∀ ω : Fin (2 * m) → ZMod 2,
      bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω +
        bentDualZMod2 f₃ ω + bentDualZMod2 f₄ ω = 1)
    (ω : Fin (2 * m) → ZMod 2) (u₁ u₂ : ZMod 2) :
    bentDualZMod2 (evenFourConcat f₁ f₂ f₃ f₄) (evenFourConcatVec ω u₁ u₂) =
      bentDualZMod2 f₁ ω * bentDualZMod2 f₂ ω +
        bentDualZMod2 f₁ ω * bentDualZMod2 f₃ ω +
        bentDualZMod2 f₂ ω * bentDualZMod2 f₃ ω +
        u₁ * (bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω) +
        u₂ * (bentDualZMod2 f₁ ω + bentDualZMod2 f₃ ω) +
        u₁ * u₂ := by
  have hfcat : IsBentZMod2 (evenFourConcat f₁ f₂ f₃ f₄) :=
    (isBentZMod2_evenFourConcat_iff hf₁ hf₂ hf₃ hf₄).mpr hdual
  have hpar : bentDualZMod2 f₁ ω + (bentDualZMod2 f₂ ω + u₂) +
      (bentDualZMod2 f₃ ω + u₁) + (bentDualZMod2 f₄ ω + (u₁ + u₂)) = 1 := by
    rw [dual_parity_cancel, hdual ω]
  have hw_lhs := walshHadamardInt_eq_two_pow_mul_zmod2SignInt_bentDualZMod2 hfcat
    (evenFourConcatVec ω u₁ u₂)
  have hw_rhs : walshHadamardInt (evenFourConcat f₁ f₂ f₃ f₄) (evenFourConcatVec ω u₁ u₂) =
      (2 : ℤ) ^ (m + 1) * zmod2SignInt
        (bentDualZMod2 f₁ ω * bentDualZMod2 f₂ ω +
          bentDualZMod2 f₁ ω * bentDualZMod2 f₃ ω +
          bentDualZMod2 f₂ ω * bentDualZMod2 f₃ ω +
          u₁ * (bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω) +
          u₂ * (bentDualZMod2 f₁ ω + bentDualZMod2 f₃ ω) +
          u₁ * u₂) := by
    rw [walshHadamardInt_evenFourConcat_eq_fourConcat,
      walshHadamardInt_fourConcat_eq_two_pow_mul_sum hf₁ hf₂ hf₃ hf₄ ω u₁ u₂,
      sign_sum_four_eq_two_mul_of_sum_eq_one hpar]
    have hexpand : bentDualZMod2 f₁ ω * (bentDualZMod2 f₂ ω + u₂) +
        bentDualZMod2 f₁ ω * (bentDualZMod2 f₃ ω + u₁) +
        (bentDualZMod2 f₂ ω + u₂) * (bentDualZMod2 f₃ ω + u₁) =
        bentDualZMod2 f₁ ω * bentDualZMod2 f₂ ω +
          bentDualZMod2 f₁ ω * bentDualZMod2 f₃ ω +
          bentDualZMod2 f₂ ω * bentDualZMod2 f₃ ω +
          u₁ * (bentDualZMod2 f₁ ω + bentDualZMod2 f₂ ω) +
          u₂ * (bentDualZMod2 f₁ ω + bentDualZMod2 f₃ ω) +
          u₁ * u₂ := by ring
    rw [hexpand, pow_succ]; ring
  apply zmod2SignInt_injective
  exact mul_left_cancel₀ (by positivity : (2 : ℤ) ^ (m + 1) ≠ 0) (hw_lhs.symm.trans hw_rhs)

/-! ### Concrete Benchmark Witnesses on $\mathbb{F}_2^4$ -/

/-- On $\mathbb{F}_2^4$ ($m = 1$), concatenating three copies of the quadratic bent function
$x \mapsto x_0 x_1$ on $\mathbb{F}_2^2$ with its complement $x \mapsto x_0 x_1 + 1$ produces a bent
Boolean function via the Hodžić–Pasalic–Wei dual-bent criterion. -/
theorem isBentZMod2_evenFourConcat_mul_fin_two :
    IsBentZMod2 (evenFourConcat (m := 1) (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)
      (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)
      (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1 + 1)) := by
  let g : (Fin (2 * 1) → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  have hg : IsBentZMod2 g := isBentZMod2_and_algDeg_and_noLinearStructures_mul_fin_two.1
  have hg1 : IsBentZMod2 (g + 1) := isBentZMod2_add_one hg
  change IsBentZMod2 (evenFourConcat g g g (g + 1))
  rw [isBentZMod2_evenFourConcat_iff hg hg hg hg1]; intro ω
  rw [bentDualZMod2_add_one hg, Pi.add_apply, Pi.one_apply, add_self_zmod2, zero_add]
  calc bentDualZMod2 g ω + (bentDualZMod2 g ω + 1)
      = (bentDualZMod2 g ω + bentDualZMod2 g ω) + 1 := by abel
    _ = 1 := by rw [add_self_zmod2, zero_add]

/-- Sharpness of the dual-bent parity condition on $\mathbb{F}_2^4$ ($m = 1$): concatenating four
identical copies of the bent function $x \mapsto x_0 x_1$ on $\mathbb{F}_2^2$ violates
$f_1^* + f_2^* + f_3^* + f_4^* = 1$ and is therefore not bent. -/
theorem not_isBentZMod2_evenFourConcat_self_mul_fin_two :
    ¬ IsBentZMod2 (evenFourConcat (m := 1) (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)
      (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1) (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)
      (fun x : Fin 2 → ZMod 2 ↦ x 0 * x 1)) := by
  let g : (Fin (2 * 1) → ZMod 2) → ZMod 2 := fun x ↦ x 0 * x 1
  have hg : IsBentZMod2 g := isBentZMod2_and_algDeg_and_noLinearStructures_mul_fin_two.1
  change ¬ IsBentZMod2 (evenFourConcat g g g g)
  rw [isBentZMod2_evenFourConcat_iff hg hg hg hg]; intro h
  have h0 := h 0; rw [add_self_zmod2, zero_add, add_self_zmod2] at h0
  exact zero_ne_one h0

end WalshAndDualBent

end BooleanFunction
