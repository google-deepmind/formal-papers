module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Algebra.Quaternion.ComplexMatrix

/-!
# The Symplectic Complex Adjoint Representation and Compact Symplectic Intersection

Writing each real quaternion uniquely in right complex coordinates as
$q = \iota_{\mathbb{C}}(c_1(q)) + \iota_{\mathbb{C}}(c_2(q))\mathbf{j}$ with
$c_1(q), c_2(q) \in \mathbb{C}$ embeds rectangular quaternionic matrices
$M_{m \times n}(\mathbb{H})$ $\mathbb{R}$-linearly into $(m \sqcup m) \times (n \sqcup n)$ block
complex matrices via the **complex adjoint representation**
\[
  \chi_{m,n}(Q) =
  \begin{pmatrix} Q^{(1)} & Q^{(2)} \\ -\overline{Q^{(2)}} & \overline{Q^{(1)}} \end{pmatrix}.
\]
On coordinate columns $\Phi_n(x) = (c_1 \circ x,\; -\overline{c_2 \circ x}) \in
\mathbb{C}^{n \sqcup n}$, $\chi_{m,n}$ intertwines left matrix-vector multiplication with right
complex scalar multiplication, intertwines right multiplication by $\mathbf{j}$ with
$-J_n \overline{(-)}$, and decomposes the quaternionic Hermitian inner product
$\langle x, y \rangle_{\mathbb{H}} = \sum_{r \in n} \overline{x_r}\,y_r$ into its complex
Hermitian part ($c_1$) and complex symplectic part ($c_2$).

On square matrices, $\chi_n$ promotes to an injective $\mathbb{R}$-star-algebra homomorphism whose
image is cut out by the symplectic reality relation $M J_n = J_m \overline{M}$, agrees on
$1 \times 1$
matrices with `Quaternion.toComplexMatrix` up to `Fin 1 ⊕ Fin 1 ≃ Fin 2`, and restricts on unitary
elements to **Chevalley's compact symplectic intersection isomorphism**
\[
  \mathrm{U}_n(\mathbb{H}) \xrightarrow{\;\sim\;}
  \mathrm{U}(n \sqcup n, \mathbb{C}) \cap \mathrm{Sp}(n, \mathbb{C}).
\]

## Main declarations

* `Quaternion.cFst`, `Quaternion.cSnd`: first and second right complex components
  $c_1(q) = a + b i$ and $c_2(q) = c + d i$ of
  $q = a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k} \in \mathbb{H}$,
  with `Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j`, `Quaternion.ext_cFst_cSnd`, and
  `Quaternion.normSq_eq_normSq_cFst_add_normSq_cSnd`.
* `Quaternion.vecToComplex`: $\mathbb{R}$-linear column coordinate equivalence
  `(n → ℍ[ℝ]) ≃ₗ[ℝ] (n ⊕ n → ℂ)` sending `x` to `Sum.elim (cFst ∘ x) (-star ∘ cSnd ∘ x)`, with
  right $\mathbb{C}$-action, right $\mathbf{j}$-action, and symplectic-Hermitian pairing formulas
  (`Quaternion.cFst_star_dotProduct`, `Quaternion.cSnd_star_dotProduct`,
  `Quaternion.re_star_dotProduct`).
* `Matrix.quatToComplex`, `Matrix.quatToComplexLinearMap`, `Matrix.quatToComplexStarAlgHom`:
  the complex adjoint matrix map on rectangular matrices, its $\mathbb{R}$-linear bundling, and its
  square $\mathbb{R}$-star-algebra homomorphism bundling, together with entry, block-commutation
  (`Matrix.reindex_sumSumSumComm_quatToComplex_fromBlocks`), trace, Hermitian, and `Fin 1`
  bridge/determinant formulas (`Matrix.reindex_finSumFinEquiv_quatToComplex`,
  `Matrix.det_quatToComplex_fin_one`).
* `Matrix.quatToComplex_mul_J`, `Matrix.mem_range_quatToComplex_iff`: symplectic reality
  characterization $M \in \mathrm{Im}(\chi_{m,n}) \iff M J_n = J_m \overline{M}$.
* `Matrix.quatToComplex_mem_unitaryGroup`, `Matrix.quatToComplex_mem_symplecticGroup`,
  `Matrix.mem_unitary_and_symplectic_iff_exists_quatUnitary`,
  `Matrix.quatUnitaryEquivUnitaryInfSymplectic`: Chevalley's compact symplectic intersection
  characterization and explicit multiplicative group equivalence
  `unitary (Matrix n n ℍ[ℝ]) ≃* ↥(Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ)`,
  accompanied by separation and non-vacuity witnesses
  (`Matrix.exists_mem_unitaryGroup_not_mem_range_quatToComplex`,
  `Matrix.exists_mem_symplecticGroup_not_mem_unitaryGroup`,
  `Matrix.exists_ne_one_mem_unitary_quaternion`, `Matrix.exists_ne_one_mem_range_quatToComplex`).
-/

public section

open scoped Quaternion Matrix

namespace Quaternion

/-! ### Right complex components of a quaternion -/

/-- The first right complex component $c_1(q) = a + b i \in \mathbb{C}$ of a real quaternion
$q = a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k} \in \mathbb{H}$. -/
def cFst (q : ℍ[ℝ]) : ℂ :=
  ⟨q.re, q.imI⟩

/-- Defining formula for `Quaternion.cFst`. -/
theorem cFst_def (q : ℍ[ℝ]) : cFst q = ⟨q.re, q.imI⟩ :=
  (rfl)

/-- The second right complex component $c_2(q) = c + d i \in \mathbb{C}$ of a real quaternion
$q = a + b\mathbf{i} + c\mathbf{j} + d\mathbf{k} \in \mathbb{H}$, satisfying
$q = \iota_{\mathbb{C}}(c_1(q)) + \iota_{\mathbb{C}}(c_2(q))\mathbf{j}$. -/
def cSnd (q : ℍ[ℝ]) : ℂ :=
  ⟨q.imJ, q.imK⟩

/-- Defining formula for `Quaternion.cSnd`. -/
theorem cSnd_def (q : ℍ[ℝ]) : cSnd q = ⟨q.imJ, q.imK⟩ :=
  (rfl)

/-- The real part of `cFst q` equals `q.re`. -/
@[simp, grind =]
theorem cFst_re (q : ℍ[ℝ]) : (cFst q).re = q.re :=
  (rfl)

/-- The imaginary part of `cFst q` equals `q.imI`. -/
@[simp, grind =]
theorem cFst_im (q : ℍ[ℝ]) : (cFst q).im = q.imI :=
  (rfl)

/-- The real part of `cSnd q` equals `q.imJ`. -/
@[simp, grind =]
theorem cSnd_re (q : ℍ[ℝ]) : (cSnd q).re = q.imJ :=
  (rfl)

/-- The imaginary part of `cSnd q` equals `q.imK`. -/
@[simp, grind =]
theorem cSnd_im (q : ℍ[ℝ]) : (cSnd q).im = q.imK :=
  (rfl)

/-- The first right complex component of `0 : ℍ[ℝ]` is `0`. -/
@[simp, grind =]
theorem cFst_zero : cFst 0 = 0 :=
  Complex.ext rfl rfl

/-- The second right complex component of `0 : ℍ[ℝ]` is `0`. -/
@[simp, grind =]
theorem cSnd_zero : cSnd 0 = 0 :=
  Complex.ext rfl rfl

/-- The first right complex component of `1 : ℍ[ℝ]` is `1`. -/
@[simp, grind =]
theorem cFst_one : cFst 1 = 1 :=
  Complex.ext rfl rfl

/-- The second right complex component of `1 : ℍ[ℝ]` is `0`. -/
@[simp, grind =]
theorem cSnd_one : cSnd 1 = 0 :=
  Complex.ext rfl rfl

/-- The first right complex component preserves quaternion addition. -/
@[simp, grind =]
theorem cFst_add (p q : ℍ[ℝ]) : cFst (p + q) = cFst p + cFst q :=
  Complex.ext rfl rfl

/-- The second right complex component preserves quaternion addition. -/
@[simp, grind =]
theorem cSnd_add (p q : ℍ[ℝ]) : cSnd (p + q) = cSnd p + cSnd q :=
  Complex.ext rfl rfl

/-- The first right complex component preserves quaternion subtraction. -/
@[simp, grind =]
theorem cFst_sub (p q : ℍ[ℝ]) : cFst (p - q) = cFst p - cFst q :=
  Complex.ext rfl rfl

/-- The second right complex component preserves quaternion subtraction. -/
@[simp, grind =]
theorem cSnd_sub (p q : ℍ[ℝ]) : cSnd (p - q) = cSnd p - cSnd q :=
  Complex.ext rfl rfl

/-- The first right complex component preserves quaternion negation. -/
@[simp, grind =]
theorem cFst_neg (q : ℍ[ℝ]) : cFst (-q) = -cFst q :=
  Complex.ext rfl rfl

/-- The second right complex component preserves quaternion negation. -/
@[simp, grind =]
theorem cSnd_neg (q : ℍ[ℝ]) : cSnd (-q) = -cSnd q :=
  Complex.ext rfl rfl

/-- The first right complex component preserves real scalar multiplication. -/
@[simp, grind =]
theorem cFst_smul (r : ℝ) (q : ℍ[ℝ]) : cFst (r • q) = r • cFst q := by
  apply Complex.ext <;> simp

/-- The second right complex component preserves real scalar multiplication. -/
@[simp, grind =]
theorem cSnd_smul (r : ℝ) (q : ℍ[ℝ]) : cSnd (r • q) = r • cSnd q := by
  apply Complex.ext <;> simp

/-- Quaternion conjugation conjugates the first right complex component. -/
@[simp, grind =]
theorem cFst_star (q : ℍ[ℝ]) : cFst (star q) = star (cFst q) := by
  apply Complex.ext <;> simp

/-- Quaternion conjugation negates the second right complex component. -/
@[simp, grind =]
theorem cSnd_star (q : ℍ[ℝ]) : cSnd (star q) = -cSnd q := by
  apply Complex.ext <;> simp

/-- The first right complex component of an embedded complex number `(z : ℍ[ℝ])` is `z`. -/
@[simp, grind =]
theorem cFst_coeComplex (z : ℂ) : cFst (z : ℍ[ℝ]) = z :=
  Complex.ext rfl rfl

/-- The second right complex component of an embedded complex number `(z : ℍ[ℝ])` is `0`. -/
@[simp, grind =]
theorem cSnd_coeComplex (z : ℂ) : cSnd (z : ℍ[ℝ]) = 0 :=
  Complex.ext rfl rfl

/-- The first right complex component of an embedded real number `(r : ℍ[ℝ])` is `(r : ℂ)`. -/
@[simp, grind =]
theorem cFst_coe (r : ℝ) : cFst (r : ℍ[ℝ]) = r :=
  Complex.ext rfl rfl

/-- The second right complex component of an embedded real number `(r : ℍ[ℝ])` is `0`. -/
@[simp, grind =]
theorem cSnd_coe (r : ℝ) : cSnd (r : ℍ[ℝ]) = 0 :=
  Complex.ext rfl rfl

/-- The first right complex component of the quaternion unit `j = ⟨0, 0, 1, 0⟩` is `0`. -/
@[simp, grind =]
theorem cFst_j : cFst (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = 0 :=
  Complex.ext rfl rfl

/-- The second right complex component of the quaternion unit `j = ⟨0, 0, 1, 0⟩` is `1`. -/
@[simp, grind =]
theorem cSnd_j : cSnd (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) = 1 :=
  Complex.ext rfl rfl

/-- Multiplication formula for the first right complex component of `p * q`. -/
@[simp, grind =]
theorem cFst_mul (p q : ℍ[ℝ]) :
    cFst (p * q) = cFst p * cFst q - cSnd p * star (cSnd q) := by
  apply Complex.ext <;> simp <;> ring

/-- Multiplication formula for the second right complex component of `p * q`. -/
@[simp, grind =]
theorem cSnd_mul (p q : ℍ[ℝ]) :
    cSnd (p * q) = cFst p * cSnd q + cSnd p * star (cFst q) := by
  apply Complex.ext <;> simp <;> ring

/-- The first right complex component commutes with finite sums. -/
@[simp, grind =]
theorem cFst_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    cFst (∑ i ∈ s, f i) = ∑ i ∈ s, cFst (f i) :=
  map_sum (AddMonoidHom.mk' cFst cFst_add) f s

/-- The second right complex component commutes with finite sums. -/
@[simp, grind =]
theorem cSnd_sum {ι : Type*} (s : Finset ι) (f : ι → ℍ[ℝ]) :
    cSnd (∑ i ∈ s, f i) = ∑ i ∈ s, cSnd (f i) :=
  map_sum (AddMonoidHom.mk' cSnd cSnd_add) f s

/-- Right complex coordinate reconstruction: every quaternion $q \in \mathbb{H}$ decomposes as
$\iota_{\mathbb{C}}(c_1(q)) + \iota_{\mathbb{C}}(c_2(q))\mathbf{j}$. -/
theorem ofComplex_cFst_add_ofComplex_cSnd_mul_j (q : ℍ[ℝ]) :
    ofComplex (cFst q) + ofComplex (cSnd q) * ⟨0, 0, 1, 0⟩ = q := by
  ext <;> simp

/-- Two quaternions are equal whenever their two right complex components agree. -/
theorem ext_cFst_cSnd {p q : ℍ[ℝ]} (h₁ : cFst p = cFst q) (h₂ : cSnd p = cSnd q) :
    p = q := by
  rw [← ofComplex_cFst_add_ofComplex_cSnd_mul_j p, ← ofComplex_cFst_add_ofComplex_cSnd_mul_j q,
    h₁, h₂]

/-- The reduced norm squared of a quaternion equals the sum of the squared moduli of its two
right complex components. -/
theorem normSq_eq_normSq_cFst_add_normSq_cSnd (q : ℍ[ℝ]) :
    Quaternion.normSq q = Complex.normSq (cFst q) + Complex.normSq (cSnd q) := by
  rw [Quaternion.normSq_def', Complex.normSq_apply, Complex.normSq_apply]
  simp only [cFst_re, cFst_im, cSnd_re, cSnd_im]
  ring

/-! ### Complex column coordinate equivalence and equivariance -/

/-- The complex column coordinate $\mathbb{R}$-linear equivalence
$\Phi_n : \mathbb{H}^n \xrightarrow{\sim} \mathbb{C}^{n \sqcup n}$ sending $x \in \mathbb{H}^n$
to $(c_1 \circ x,\; -\overline{c_2 \circ x})$ with explicit inverse
$(u, w) \mapsto \iota_{\mathbb{C}} \circ u - (\iota_{\mathbb{C}} \circ \overline{w})\mathbf{j}$. -/
def vecToComplex (n : Type*) : (n → ℍ[ℝ]) ≃ₗ[ℝ] (n ⊕ n → ℂ) where
  toFun x := Sum.elim (fun r ↦ cFst (x r)) (fun r ↦ -star (cSnd (x r)))
  map_add' x y := by
    ext s
    rcases s with r | r <;> simp [add_comm]
  map_smul' c x := by
    ext s
    rcases s with r | r <;> simp
  invFun w r := ofComplex (w (Sum.inl r)) - ofComplex (star (w (Sum.inr r))) * ⟨0, 0, 1, 0⟩
  left_inv x := by
    ext r <;> simp
  right_inv w := by
    ext s
    rcases s with r | r <;> apply Complex.ext <;> simp

/-- Defining formula for `Quaternion.vecToComplex`. -/
theorem vecToComplex_def {n : Type*} (x : n → ℍ[ℝ]) :
    vecToComplex n x = Sum.elim (fun r ↦ cFst (x r)) (fun r ↦ -star (cSnd (x r))) :=
  (rfl)

/-- The upper block entry `Sum.inl r` of `vecToComplex n x` is `cFst (x r)`. -/
@[simp, grind =]
theorem vecToComplex_apply_inl {n : Type*} (x : n → ℍ[ℝ]) (r : n) :
    vecToComplex n x (Sum.inl r) = cFst (x r) :=
  (rfl)

/-- The lower block entry `Sum.inr r` of `vecToComplex n x` is `-star (cSnd (x r))`. -/
@[simp, grind =]
theorem vecToComplex_apply_inr {n : Type*} (x : n → ℍ[ℝ]) (r : n) :
    vecToComplex n x (Sum.inr r) = -star (cSnd (x r)) :=
  (rfl)

/-- Coordinate formula for the inverse equivalence `(vecToComplex n).symm`. -/
@[simp, grind =]
theorem vecToComplex_symm_apply {n : Type*} (w : n ⊕ n → ℂ) (r : n) :
    (vecToComplex n).symm w r =
      ofComplex (w (Sum.inl r)) - ofComplex (star (w (Sum.inr r))) * ⟨0, 0, 1, 0⟩ :=
  (rfl)

/-- Under `vecToComplex n`, the `r`-th standard quaternionic basis vector maps to the `Sum.inl r`
standard complex basis vector. -/
@[simp, grind =]
theorem vecToComplex_single_one {n : Type*} [DecidableEq n] (r : n) :
    vecToComplex n (Pi.single r 1) = Pi.single (Sum.inl r) 1 := by
  ext s
  rcases s with i | i <;> by_cases h : i = r <;> simp [h]

/-- Right complex scalar equivariance of `Quaternion.vecToComplex`: right multiplication of a
quaternionic column vector by $\iota_{\mathbb{C}}(z)$ corresponds to left complex scalar
multiplication by $z \in \mathbb{C}$. -/
theorem vecToComplex_mul_ofComplex {n : Type*} (x : n → ℍ[ℝ]) (z : ℂ) :
    vecToComplex n (fun r ↦ x r * ofComplex z) = z • vecToComplex n x := by
  ext s
  rcases s with r | r <;> apply Complex.ext <;> simp <;> ring

/-- Right $\mathbf{j}$-multiplication equivariance of `Quaternion.vecToComplex`: right
multiplication of $x \in \mathbb{H}^n$ by $\mathbf{j}$ corresponds to
$-J_n \overline{\Phi_n(x)}$. -/
theorem vecToComplex_mul_j {n : Type*} [Fintype n] [DecidableEq n] (x : n → ℍ[ℝ]) :
    vecToComplex n (fun r ↦ x r * ⟨0, 0, 1, 0⟩) =
      -(Matrix.J n ℂ *ᵥ star (vecToComplex n x)) := by
  ext s
  rcases s with r | r <;> apply Complex.ext <;>
    simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Pi.star_def]

/-- First right complex component of the quaternionic Hermitian inner product
$\langle x, y \rangle_{\mathbb{H}} = \sum_r \overline{x_r}\,y_r$: it equals the standard complex
Hermitian inner product of $\Phi_n(x)$ and $\Phi_n(y)$. -/
theorem cFst_star_dotProduct {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    cFst (star x ⬝ᵥ y) = star (vecToComplex n x) ⬝ᵥ vecToComplex n y := by
  rw [dotProduct, cFst_sum, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [mul_comm]

/-- Second right complex component of the quaternionic Hermitian inner product
$\langle x, y \rangle_{\mathbb{H}}$: it equals the pairing
$\overline{\Phi_n(x)} \cdot (J_n \overline{\Phi_n(y)})$. -/
theorem cSnd_star_dotProduct {n : Type*} [Fintype n] [DecidableEq n] (x y : n → ℍ[ℝ]) :
    cSnd (star x ⬝ᵥ y) =
      star (vecToComplex n x) ⬝ᵥ (Matrix.J n ℂ *ᵥ star (vecToComplex n y)) := by
  rw [dotProduct, cSnd_sum, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Pi.star_def]

/-- Conjugate-symplectic form of `Quaternion.cSnd_star_dotProduct`:
$c_2(\langle x, y \rangle_{\mathbb{H}}) = \overline{\Phi_n(x)^{\mathsf{T}} J_n \Phi_n(y)}$. -/
theorem cSnd_star_dotProduct_eq_star {n : Type*} [Fintype n] [DecidableEq n]
    (x y : n → ℍ[ℝ]) :
    cSnd (star x ⬝ᵥ y) =
      star (vecToComplex n x ⬝ᵥ (Matrix.J n ℂ *ᵥ vecToComplex n y)) := by
  rw [cSnd_star_dotProduct, dotProduct, dotProduct, star_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases s with r | r <;>
    simp [Matrix.J, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Pi.star_def]

/-- The real part of the quaternionic Hermitian inner product agrees with the real part of the
complex Hermitian inner product of the image columns under `Quaternion.vecToComplex`. -/
theorem re_star_dotProduct {n : Type*} [Fintype n] (x y : n → ℍ[ℝ]) :
    (star x ⬝ᵥ y).re = (star (vecToComplex n x) ⬝ᵥ vecToComplex n y).re := by
  rw [← cFst_re, cFst_star_dotProduct]

end Quaternion

namespace Matrix

/-! ### Complex adjoint matrix representation -/

section Rectangular

variable {m n p : Type*}

/-- The complex adjoint matrix $\chi_{m,n}(Q) \in M_{(m \sqcup m) \times (n \sqcup n)}(\mathbb{C})$
of a rectangular quaternionic matrix $Q \in M_{m \times n}(\mathbb{H})$, formed from the right
complex component blocks $Q^{(1)} = c_1 \circ Q$ and $Q^{(2)} = c_2 \circ Q$ as
blocks $Q^{(1)}$ and $Q^{(2)}$ on the first row and $-\overline{Q^{(2)}}$, $\overline{Q^{(1)}}$
on the second row. -/
def quatToComplex (Q : Matrix m n ℍ[ℝ]) : Matrix (m ⊕ m) (n ⊕ n) ℂ :=
  Matrix.fromBlocks (Q.map Quaternion.cFst) (Q.map Quaternion.cSnd)
    (-(Q.map (star ∘ Quaternion.cSnd))) (Q.map (star ∘ Quaternion.cFst))

/-- Defining block formula for `Matrix.quatToComplex`. -/
theorem quatToComplex_def (Q : Matrix m n ℍ[ℝ]) :
    quatToComplex Q =
      Matrix.fromBlocks (Q.map Quaternion.cFst) (Q.map Quaternion.cSnd)
        (-(Q.map (star ∘ Quaternion.cSnd))) (Q.map (star ∘ Quaternion.cFst)) :=
  (rfl)

/-- The upper-left `(Sum.inl i, Sum.inl j)` entry of `quatToComplex Q` is `cFst (Q i j)`. -/
@[simp, grind =]
theorem quatToComplex_inl_inl (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatToComplex Q (Sum.inl i) (Sum.inl j) = Quaternion.cFst (Q i j) :=
  (rfl)

/-- The upper-right `(Sum.inl i, Sum.inr j)` entry of `quatToComplex Q` is `cSnd (Q i j)`. -/
@[simp, grind =]
theorem quatToComplex_inl_inr (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatToComplex Q (Sum.inl i) (Sum.inr j) = Quaternion.cSnd (Q i j) :=
  (rfl)

/-- The lower-left `(Sum.inr i, Sum.inl j)` entry of `quatToComplex Q` is
`-star (cSnd (Q i j))`. -/
@[simp, grind =]
theorem quatToComplex_inr_inl (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatToComplex Q (Sum.inr i) (Sum.inl j) = -star (Quaternion.cSnd (Q i j)) :=
  (rfl)

/-- The lower-right `(Sum.inr i, Sum.inr j)` entry of `quatToComplex Q` is
`star (cFst (Q i j))`. -/
@[simp, grind =]
theorem quatToComplex_inr_inr (Q : Matrix m n ℍ[ℝ]) (i : m) (j : n) :
    quatToComplex Q (Sum.inr i) (Sum.inr j) = star (Quaternion.cFst (Q i j)) :=
  (rfl)

/-- The complex adjoint matrix of `0` is `0`. -/
@[simp, grind =]
theorem quatToComplex_zero : quatToComplex (0 : Matrix m n ℍ[ℝ]) = 0 := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp

/-- The complex adjoint matrix of the identity matrix `1` is `1`. -/
@[simp, grind =]
theorem quatToComplex_one [DecidableEq n] : quatToComplex (1 : Matrix n n ℍ[ℝ]) = 1 := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;>
    by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- `Matrix.quatToComplex` preserves matrix addition. -/
@[simp, grind =]
theorem quatToComplex_add (P Q : Matrix m n ℍ[ℝ]) :
    quatToComplex (P + Q) = quatToComplex P + quatToComplex Q := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp [add_comm]

/-- `Matrix.quatToComplex` preserves matrix subtraction. -/
@[simp, grind =]
theorem quatToComplex_sub (P Q : Matrix m n ℍ[ℝ]) :
    quatToComplex (P - Q) = quatToComplex P - quatToComplex Q := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp [sub_eq_add_neg, add_comm]

/-- `Matrix.quatToComplex` preserves matrix negation. -/
@[simp, grind =]
theorem quatToComplex_neg (Q : Matrix m n ℍ[ℝ]) :
    quatToComplex (-Q) = -quatToComplex Q := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp

/-- `Matrix.quatToComplex` preserves real scalar multiplication. -/
@[simp, grind =]
theorem quatToComplex_smul (r : ℝ) (Q : Matrix m n ℍ[ℝ]) :
    quatToComplex (r • Q) = r • quatToComplex Q := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> simp

/-- `Matrix.quatToComplex` commutes with conjugate transposition. -/
@[simp, grind =]
theorem quatToComplex_conjTranspose (Q : Matrix m n ℍ[ℝ]) :
    quatToComplex Qᴴ = (quatToComplex Q)ᴴ := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp [conjTranspose_apply]

/-- `Matrix.quatToComplex` preserves rectangular matrix multiplication. -/
@[simp, grind =]
theorem quatToComplex_mul [Fintype n] (P : Matrix m n ℍ[ℝ]) (Q : Matrix n p ℍ[ℝ]) :
    quatToComplex (P * Q) = quatToComplex P * quatToComplex Q := by
  ext r s
  rcases r with i | i <;> rcases s with j | j
  · rw [quatToComplex_inl_inl, Matrix.mul_apply, Quaternion.cFst_sum, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [sub_eq_add_neg]
  · rw [quatToComplex_inl_inr, Matrix.mul_apply, Quaternion.cSnd_sum, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  · rw [quatToComplex_inr_inl, Matrix.mul_apply, Quaternion.cSnd_sum, star_sum,
      ← Finset.sum_neg_distrib, Matrix.mul_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [add_comm]
  · rw [quatToComplex_inr_inr, Matrix.mul_apply, Quaternion.cFst_sum, star_sum, Matrix.mul_apply,
      Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [add_comm, sub_eq_add_neg]

/-- Block formula for `Matrix.quatToComplex` evaluated on a diagonal quaternionic matrix. -/
@[simp, grind =]
theorem quatToComplex_diagonal [DecidableEq n] (d : n → ℍ[ℝ]) :
    quatToComplex (Matrix.diagonal d) =
      Matrix.fromBlocks (Matrix.diagonal fun r ↦ Quaternion.cFst (d r))
        (Matrix.diagonal fun r ↦ Quaternion.cSnd (d r))
        (-(Matrix.diagonal fun r ↦ star (Quaternion.cSnd (d r))))
        (Matrix.diagonal fun r ↦ star (Quaternion.cFst (d r))) := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> by_cases h : i = j <;> simp [h]

/-- Taking a submatrix commutes with `Matrix.quatToComplex` via `Sum.map`. -/
@[simp, grind =]
theorem quatToComplex_submatrix {k l : Type*} (Q : Matrix m n ℍ[ℝ]) (r : k → m) (c : l → n) :
    quatToComplex (Q.submatrix r c) = (quatToComplex Q).submatrix (Sum.map r r) (Sum.map c c) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> simp

/-- Reindexing a quaternionic matrix along `e₁` and `e₂` reindexes its complex adjoint matrix
along `e₁.sumCongr e₁` and `e₂.sumCongr e₂`. -/
@[grind =]
theorem quatToComplex_reindex {k l : Type*} (e₁ : m ≃ k) (e₂ : n ≃ l) (Q : Matrix m n ℍ[ℝ]) :
    quatToComplex (Matrix.reindex e₁ e₂ Q) =
      Matrix.reindex (e₁.sumCongr e₁) (e₂.sumCongr e₂) (quatToComplex Q) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, quatToComplex_submatrix]
  rfl

/-- The complex adjoint of a real matrix embedded into `ℍ[ℝ]` is block diagonal with equal
real-entry complex blocks. -/
@[simp, grind =]
theorem quatToComplex_map_coe (M : Matrix m n ℝ) :
    quatToComplex (M.map ((↑) : ℝ → ℍ[ℝ])) =
      Matrix.fromBlocks (M.map Complex.ofReal) 0 0 (M.map Complex.ofReal) := by
  ext r s
  rcases r with i | i <;> rcases s with j | j <;> simp

/-- Block commutation for `Matrix.quatToComplex`: reindexing rows and columns via
`Equiv.sumSumSumComm` transforms `quatToComplex (fromBlocks A B C D)` into
`fromBlocks (quatToComplex A) (quatToComplex B) (quatToComplex C) (quatToComplex D)`. -/
@[grind =]
theorem reindex_sumSumSumComm_quatToComplex_fromBlocks {m₁ m₂ n₁ n₂ : Type*}
    (A : Matrix m₁ n₁ ℍ[ℝ]) (B : Matrix m₁ n₂ ℍ[ℝ])
    (C : Matrix m₂ n₁ ℍ[ℝ]) (D : Matrix m₂ n₂ ℍ[ℝ]) :
    Matrix.reindex (Equiv.sumSumSumComm m₁ m₂ m₁ m₂) (Equiv.sumSumSumComm n₁ n₂ n₁ n₂)
        (quatToComplex (Matrix.fromBlocks A B C D)) =
      Matrix.fromBlocks (quatToComplex A) (quatToComplex B)
        (quatToComplex C) (quatToComplex D) := by
  ext r s
  rcases r with (i | i) | (i | i) <;> rcases s with (j | j) | (j | j) <;> simp

/-- The rectangular complex adjoint map `Matrix.quatToComplex` is injective. -/
theorem quatToComplex_injective :
    Function.Injective (quatToComplex (m := m) (n := n)) := by
  intro P Q h
  exact Matrix.ext fun i j ↦ Quaternion.ext_cFst_cSnd
    (congr_fun₂ h (Sum.inl i) (Sum.inl j))
    (congr_fun₂ h (Sum.inl i) (Sum.inr j))

/-- Two quaternionic matrices have equal complex adjoint matrices if and only if they are equal. -/
@[simp, grind =]
theorem quatToComplex_inj {P Q : Matrix m n ℍ[ℝ]} :
    quatToComplex P = quatToComplex Q ↔ P = Q :=
  quatToComplex_injective.eq_iff

/-- The complex adjoint matrix of `Q` vanishes if and only if `Q = 0`. -/
@[simp, grind =]
theorem quatToComplex_eq_zero {Q : Matrix m n ℍ[ℝ]} :
    quatToComplex Q = 0 ↔ Q = 0 := by
  rw [← quatToComplex_zero, quatToComplex_inj]

/-- The complex adjoint matrix of a square matrix `Q` equals `1` if and only if `Q = 1`. -/
@[simp, grind =]
theorem quatToComplex_eq_one [DecidableEq n] {Q : Matrix n n ℍ[ℝ]} :
    quatToComplex Q = 1 ↔ Q = 1 := by
  rw [← quatToComplex_one, quatToComplex_inj]

/-- The upper-left block of `quatToComplex Q` is `Q.map Quaternion.cFst`. -/
@[simp, grind =]
theorem toBlocks₁₁_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    (quatToComplex Q).toBlocks₁₁ = Q.map Quaternion.cFst := by
  ext i j
  rfl

/-- The upper-right block of `quatToComplex Q` is `Q.map Quaternion.cSnd`. -/
@[simp, grind =]
theorem toBlocks₁₂_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    (quatToComplex Q).toBlocks₁₂ = Q.map Quaternion.cSnd := by
  ext i j
  rfl

/-- The lower-left block of `quatToComplex Q` is `-(Q.map (star ∘ Quaternion.cSnd))`. -/
@[simp, grind =]
theorem toBlocks₂₁_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    (quatToComplex Q).toBlocks₂₁ = -(Q.map (star ∘ Quaternion.cSnd)) := by
  ext i j
  rfl

/-- The lower-right block of `quatToComplex Q` is `Q.map (star ∘ Quaternion.cFst)`. -/
@[simp, grind =]
theorem toBlocks₂₂_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    (quatToComplex Q).toBlocks₂₂ = Q.map (star ∘ Quaternion.cFst) := by
  ext i j
  rfl

/-- The rectangular complex adjoint map `Matrix.quatToComplex` bundled as an $\mathbb{R}$-linear
map `Matrix m n ℍ[ℝ] →ₗ[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℂ`. -/
def quatToComplexLinearMap (m n : Type*) :
    Matrix m n ℍ[ℝ] →ₗ[ℝ] Matrix (m ⊕ m) (n ⊕ n) ℂ where
  toFun := quatToComplex
  map_add' := quatToComplex_add
  map_smul' := quatToComplex_smul

/-- Evaluation formula for `Matrix.quatToComplexLinearMap`. -/
@[simp, grind =]
theorem quatToComplexLinearMap_apply (Q : Matrix m n ℍ[ℝ]) :
    quatToComplexLinearMap m n Q = quatToComplex Q :=
  (rfl)

/-- Matrix-vector equivariance of `Quaternion.vecToComplex` and `Matrix.quatToComplex`:
$\Phi_m(Q x) = \chi_{m,n}(Q)\,\Phi_n(x)$ for every $Q \in M_{m \times n}(\mathbb{H})$ and
$x \in \mathbb{H}^n$. -/
theorem vecToComplex_mulVec [Fintype n] (Q : Matrix m n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    Quaternion.vecToComplex m (Q *ᵥ x) = quatToComplex Q *ᵥ Quaternion.vecToComplex n x := by
  ext s
  rcases s with i | i
  · rw [Quaternion.vecToComplex_apply_inl, mulVec, dotProduct, Quaternion.cFst_sum,
      mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [sub_eq_add_neg]
  · rw [Quaternion.vecToComplex_apply_inr, mulVec, dotProduct, Quaternion.cSnd_sum, star_sum,
      ← Finset.sum_neg_distrib, mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_comm]

end Rectangular

/-! ### Square star-algebra homomorphism, Hermitian forms, trace, and `Fin 1` bridge -/

section Square

variable {n : Type*}

/-- A square quaternionic matrix is Hermitian if and only if its complex adjoint matrix is
Hermitian. -/
@[simp, grind =]
theorem isHermitian_quatToComplex_iff {H : Matrix n n ℍ[ℝ]} :
    (quatToComplex H).IsHermitian ↔ H.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.IsHermitian, ← quatToComplex_conjTranspose, quatToComplex_inj]

/-- Real-part quadratic form identity: $\mathrm{Re}(\langle x, H x \rangle_{\mathbb{H}}) =
\mathrm{Re}(\langle \Phi_n(x), \chi_n(H)\Phi_n(x) \rangle_{\mathbb{C}})$. -/
theorem re_star_dotProduct_mulVec [Fintype n] (H : Matrix n n ℍ[ℝ]) (x : n → ℍ[ℝ]) :
    (star x ⬝ᵥ (H *ᵥ x)).re =
      (star (Quaternion.vecToComplex n x) ⬝ᵥ
        (quatToComplex H *ᵥ Quaternion.vecToComplex n x)).re := by
  rw [Quaternion.re_star_dotProduct, vecToComplex_mulVec]

/-- For a quaternionic Hermitian matrix $H$, the complex Hermitian quadratic form
$\langle \Phi_n(x), \chi_n(H)\Phi_n(x) \rangle_{\mathbb{C}}$ is purely real and equals
$\mathrm{Re}(\langle x, H x \rangle_{\mathbb{H}})$ cast to $\mathbb{C}$. -/
theorem star_vecToComplex_dotProduct_quatToComplex_mulVec [Fintype n]
    {H : Matrix n n ℍ[ℝ]} (hH : H.IsHermitian) (x : n → ℍ[ℝ]) :
    star (Quaternion.vecToComplex n x) ⬝ᵥ
      (quatToComplex H *ᵥ Quaternion.vecToComplex n x) =
      (((star x ⬝ᵥ (H *ᵥ x)).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [re_star_dotProduct_mulVec]
  · have him := congrArg Complex.im
      ((isHermitian_quatToComplex_iff.mpr hH).star_dotProduct_mulVec_comm
        (Quaternion.vecToComplex n x) (Quaternion.vecToComplex n x))
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

/-- The complex trace of $\chi_n(Q)$ equals $2 \sum_{r \in n} \mathrm{Re}(Q_{r,r})$. -/
@[simp, grind =]
theorem trace_quatToComplex [Fintype n] (Q : Matrix n n ℍ[ℝ]) :
    (quatToComplex Q).trace = ((2 * ∑ r : n, (Q r r).re : ℝ) : ℂ) := by
  rw [Matrix.trace, Fintype.sum_sum_type]
  simp only [diag_apply, quatToComplex_inl_inl, quatToComplex_inr_inr, ← Finset.sum_add_distrib]
  apply Complex.ext <;> simp [two_mul, Finset.sum_add_distrib]

/-- The square complex adjoint embedding bundled as an $\mathbb{R}$-star-algebra homomorphism
`Matrix n n ℍ[ℝ] →⋆ₐ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℂ`. -/
noncomputable def quatToComplexStarAlgHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℍ[ℝ] →⋆ₐ[ℝ] Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  { AlgHom.ofLinearMap (quatToComplexLinearMap n n) quatToComplex_one quatToComplex_mul with
    map_star' := quatToComplex_conjTranspose }

/-- Evaluation formula for `Matrix.quatToComplexStarAlgHom`. -/
@[simp, grind =]
theorem quatToComplexStarAlgHom_apply [Fintype n] [DecidableEq n] (Q : Matrix n n ℍ[ℝ]) :
    quatToComplexStarAlgHom n Q = quatToComplex Q :=
  (rfl)

/-- The $\mathbb{R}$-star-algebra homomorphism `Matrix.quatToComplexStarAlgHom` is injective. -/
theorem quatToComplexStarAlgHom_injective [Fintype n] [DecidableEq n] :
    Function.Injective (quatToComplexStarAlgHom n) :=
  quatToComplex_injective

/-- On $1 \times 1$ quaternionic matrices indexed by `Fin 1`, reindexing `Matrix.quatToComplex`
along `finSumFinEquiv` recovers `Quaternion.toComplexMatrix`. -/
theorem reindex_finSumFinEquiv_quatToComplex (q : ℍ[ℝ]) :
    Matrix.reindex (finSumFinEquiv (m := 1) (n := 1)) (finSumFinEquiv (m := 1) (n := 1))
        (quatToComplex (Matrix.of fun _ _ : Fin 1 ↦ q)) =
      Quaternion.toComplexMatrix q := by
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 :=
    finSumFinEquiv_symm_apply_castAdd 0
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 :=
    finSumFinEquiv_symm_apply_natAdd 0
  rw [Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [h0, h1]

/-- The complex determinant of the complex adjoint of a $1 \times 1$ quaternionic matrix `(q)`
equals `Quaternion.normSq q`. -/
@[simp]
theorem det_quatToComplex_fin_one (q : ℍ[ℝ]) :
    (quatToComplex (Matrix.of fun _ _ : Fin 1 ↦ q)).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)),
    reindex_finSumFinEquiv_quatToComplex, Quaternion.det_toComplexMatrix]

end Square

/-! ### Symplectic reality range criterion and Chevalley's compact symplectic intersection -/

section Chevalley

variable {m n : Type*}

/-- Symplectic reality identity: every complex adjoint matrix satisfies
$\chi_{m,n}(Q)\,J_n = J_m\,\overline{\chi_{m,n}(Q)}$. -/
theorem quatToComplex_mul_J [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (Q : Matrix m n ℍ[ℝ]) :
    quatToComplex Q * Matrix.J n ℂ = Matrix.J m ℂ * (quatToComplex Q).map star := by
  simp [quatToComplex, Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_map,
    Matrix.map_neg, Function.comp_def]

private def complexBlocksToQuat (M : Matrix (m ⊕ m) (n ⊕ n) ℂ) : Matrix m n ℍ[ℝ] :=
  Matrix.of fun i j ↦
    Quaternion.ofComplex (M (Sum.inl i) (Sum.inl j)) +
      Quaternion.ofComplex (M (Sum.inl i) (Sum.inr j)) * ⟨0, 0, 1, 0⟩

private theorem complexBlocksToQuat_quatToComplex (Q : Matrix m n ℍ[ℝ]) :
    complexBlocksToQuat (quatToComplex Q) = Q :=
  Matrix.ext fun i j ↦ Quaternion.ofComplex_cFst_add_ofComplex_cSnd_mul_j (Q i j)

/-- **Symplectic reality range criterion**: a block complex matrix
$M \in M_{(m \sqcup m) \times (n \sqcup n)}(\mathbb{C})$ lies in the range of
`Matrix.quatToComplex` if and only if $M J_n = J_m \overline{M}$. -/
theorem mem_range_quatToComplex_iff [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {M : Matrix (m ⊕ m) (n ⊕ n) ℂ} :
    M ∈ Set.range (quatToComplex (m := m) (n := n)) ↔
      M * Matrix.J n ℂ = Matrix.J m ℂ * M.map star := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨Q, rfl⟩
    exact quatToComplex_mul_J Q
  · rw [← Matrix.fromBlocks_toBlocks M] at h ⊢
    simp only [Matrix.J, Matrix.fromBlocks_multiply, Matrix.fromBlocks_map,
      Matrix.mul_zero, Matrix.mul_one, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_neg,
      Matrix.neg_mul, zero_add, add_zero, Matrix.fromBlocks_inj] at h
    obtain ⟨_, _, hDA, hCB⟩ := h
    have hC : M.toBlocks₂₁ = -(M.toBlocks₁₂.map star) := neg_eq_iff_eq_neg.mp hCB
    refine ⟨complexBlocksToQuat M, ?_⟩
    rw [hC, hDA]
    ext r s
    rcases r with i | i <;> rcases s with j | j <;>
      simp [complexBlocksToQuat, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂]

/-- Every quaternionic unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ maps under
`Matrix.quatToComplex` into the complex unitary group $\mathrm{U}(n \sqcup n, \mathbb{C})$. -/
theorem quatToComplex_mem_unitaryGroup [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    quatToComplex U ∈ Matrix.unitaryGroup (n ⊕ n) ℂ :=
  Unitary.map_mem (quatToComplexStarAlgHom n) hU

/-- Every quaternionic unitary matrix $U \in \mathrm{U}_n(\mathbb{H})$ maps under
`Matrix.quatToComplex` into the complex symplectic group $\mathrm{Sp}(n, \mathbb{C})$. -/
theorem quatToComplex_mem_symplecticGroup [Fintype n] [DecidableEq n]
    {U : Matrix n n ℍ[ℝ]} (hU : U ∈ unitary (Matrix n n ℍ[ℝ])) :
    quatToComplex U ∈ Matrix.symplecticGroup n ℂ := by
  have hmul : (quatToComplex U).map star * (quatToComplex U)ᵀ = 1 := by
    simpa [UnitaryGroup.map_star_inv_eq_transpose] using
      congrArg Subtype.val
        (mul_inv_cancel (UnitaryGroup.map_star ⟨_, quatToComplex_mem_unitaryGroup hU⟩))
  rw [SymplecticGroup.mem_iff, quatToComplex_mul_J, Matrix.mul_assoc, hmul, Matrix.mul_one]

/-- **Chevalley's compact symplectic intersection theorem**: a $(n \sqcup n) \times (n \sqcup n)$
complex matrix belongs to both `Matrix.unitaryGroup (n ⊕ n) ℂ` and `Matrix.symplecticGroup n ℂ`
if and only if it is the complex adjoint matrix `Matrix.quatToComplex U` of a quaternionic unitary
matrix `U ∈ unitary (Matrix n n ℍ[ℝ])`. -/
theorem mem_unitary_and_symplectic_iff_exists_quatUnitary [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℂ} :
    M ∈ Matrix.unitaryGroup (n ⊕ n) ℂ ∧ M ∈ Matrix.symplecticGroup n ℂ ↔
      ∃ U ∈ unitary (Matrix n n ℍ[ℝ]), quatToComplex U = M := by
  refine ⟨fun ⟨hU, hS⟩ ↦ ?_, ?_⟩
  · have hmul : Mᵀ * M.map star = 1 := by
      simpa [UnitaryGroup.map_star_inv_eq_transpose] using
        congrArg Subtype.val (inv_mul_cancel (UnitaryGroup.map_star ⟨M, hU⟩))
    have hrange : M ∈ Set.range (quatToComplex (m := n) (n := n)) := by
      rw [mem_range_quatToComplex_iff]
      calc
        M * Matrix.J n ℂ = M * Matrix.J n ℂ * (Mᵀ * M.map star) := by rw [hmul, Matrix.mul_one]
        _ = (M * Matrix.J n ℂ * Mᵀ) * M.map star := by simp only [Matrix.mul_assoc]
        _ = Matrix.J n ℂ * M.map star := by rw [SymplecticGroup.mem_iff.mp hS]
    obtain ⟨U, rfl⟩ := hrange
    refine ⟨U, ⟨?_, ?_⟩, rfl⟩
    · rw [Matrix.star_eq_conjTranspose, ← quatToComplex_inj, quatToComplex_mul,
        quatToComplex_conjTranspose, quatToComplex_one]
      exact Matrix.mem_unitaryGroup_iff'.mp hU
    · rw [Matrix.star_eq_conjTranspose, ← quatToComplex_inj, quatToComplex_mul,
        quatToComplex_conjTranspose, quatToComplex_one]
      exact Matrix.mem_unitaryGroup_iff.mp hU
  · rintro ⟨U, hU, rfl⟩
    exact ⟨quatToComplex_mem_unitaryGroup hU, quatToComplex_mem_symplecticGroup hU⟩

private theorem quatToComplex_complexBlocksToQuat [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ) :
    quatToComplex (complexBlocksToQuat M) = M := by
  obtain ⟨U, _, rfl⟩ := mem_unitary_and_symplectic_iff_exists_quatUnitary.mp hM
  exact congrArg quatToComplex (complexBlocksToQuat_quatToComplex U)

private theorem complexBlocksToQuat_mem_unitary [Fintype n] [DecidableEq n]
    {M : Matrix (n ⊕ n) (n ⊕ n) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ) :
    complexBlocksToQuat M ∈ unitary (Matrix n n ℍ[ℝ]) := by
  obtain ⟨U, hU, rfl⟩ := mem_unitary_and_symplectic_iff_exists_quatUnitary.mp hM
  rwa [complexBlocksToQuat_quatToComplex]

/-- **Chevalley's compact symplectic group isomorphism**: the multiplicative equivalence
identifying the quaternionic unitary group `unitary (Matrix n n ℍ[ℝ])` with the intersection
`Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ` via `Matrix.quatToComplex`. -/
def quatUnitaryEquivUnitaryInfSymplectic (n : Type*) [Fintype n] [DecidableEq n] :
    unitary (Matrix n n ℍ[ℝ]) ≃*
      ↥(Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ) where
  toFun U := ⟨quatToComplex U.val, quatToComplex_mem_unitaryGroup U.property,
    quatToComplex_mem_symplecticGroup U.property⟩
  invFun M := ⟨complexBlocksToQuat M.val, complexBlocksToQuat_mem_unitary M.property⟩
  left_inv U := Subtype.ext (complexBlocksToQuat_quatToComplex U.val)
  right_inv M := Subtype.ext (quatToComplex_complexBlocksToQuat M.property)
  map_mul' U V := Subtype.ext (quatToComplex_mul U.val V.val)

/-- The underlying complex matrix of `quatUnitaryEquivUnitaryInfSymplectic n U` is
`quatToComplex U.1`. -/
@[simp, grind =]
theorem coe_quatUnitaryEquivUnitaryInfSymplectic_apply [Fintype n] [DecidableEq n]
    (U : unitary (Matrix n n ℍ[ℝ])) :
    ((quatUnitaryEquivUnitaryInfSymplectic n U :
      ↥(Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ)) :
      Matrix (n ⊕ n) (n ⊕ n) ℂ) = quatToComplex U.val :=
  (rfl)

/-- Applying `Matrix.quatToComplex` to the inverse image
`(quatUnitaryEquivUnitaryInfSymplectic n).symm M` recovers `M.1`. -/
@[simp]
theorem quatToComplex_coe_quatUnitaryEquivUnitaryInfSymplectic_symm_apply
    [Fintype n] [DecidableEq n]
    (M : ↥(Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ)) :
    quatToComplex (((quatUnitaryEquivUnitaryInfSymplectic n).symm M).val) = M.val :=
  quatToComplex_complexBlocksToQuat M.property

/-- Entry formula for the inverse equivalence `(quatUnitaryEquivUnitaryInfSymplectic n).symm`. -/
@[simp]
theorem coe_quatUnitaryEquivUnitaryInfSymplectic_symm_apply [Fintype n] [DecidableEq n]
    (M : ↥(Matrix.unitaryGroup (n ⊕ n) ℂ ⊓ Matrix.symplecticGroup n ℂ)) (i j : n) :
    ((quatUnitaryEquivUnitaryInfSymplectic n).symm M).val i j =
      Quaternion.ofComplex (M.val (Sum.inl i) (Sum.inl j)) +
        Quaternion.ofComplex (M.val (Sum.inl i) (Sum.inr j)) * ⟨0, 0, 1, 0⟩ := by
  change complexBlocksToQuat M.val i j = _
  rfl

/-! ### Separation and non-vacuity witnesses -/

/-- Separation witness: `Complex.I • 1` belongs to `Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ`
(a nontrivial $2 \times 2$ complex matrix algebra) yet lies outside both `Set.range quatToComplex`
and `Matrix.symplecticGroup (Fin 1) ℂ`. -/
theorem exists_mem_unitaryGroup_not_mem_range_quatToComplex :
    ∃ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ,
      M ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ ∧
        M ∉ Set.range (quatToComplex (m := Fin 1) (n := Fin 1)) ∧
        M ∉ Matrix.symplecticGroup (Fin 1) ℂ := by
  refine ⟨Complex.I • 1, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp [smul_smul]
  · rintro ⟨Q, hQ⟩
    have h1 := congr_fun₂ hQ (Sum.inl 0) (Sum.inl 0)
    have h2 := congr_fun₂ hQ (Sum.inr 0) (Sum.inr 0)
    simp only [quatToComplex_inl_inl, quatToComplex_inr_inr, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1 h2
    rw [h1] at h2
    have him := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_I, Complex.neg_im, Complex.I_im] at him
    norm_num at him
  · rw [SymplecticGroup.mem_iff]
    intro h
    have h0 := congr_fun₂ h (Sum.inr 0) (Sum.inl 0)
    simp [Matrix.J, Matrix.transpose_smul] at h0
    norm_num at h0

/-- Separation witness: the hyperbolic scaling matrix `fromBlocks (2 • 1) 0 0 (2⁻¹ • 1)` belongs
to `Matrix.symplecticGroup (Fin 1) ℂ` yet lies outside `Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ`. -/
theorem exists_mem_symplecticGroup_not_mem_unitaryGroup :
    ∃ M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ,
      M ∈ Matrix.symplecticGroup (Fin 1) ℂ ∧
        M ∉ Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ := by
  refine ⟨Matrix.fromBlocks ((2 : ℂ) • 1) 0 0 ((2⁻¹ : ℂ) • 1), ?_, ?_⟩
  · rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [Matrix.transpose_smul, smul_smul]
  · rw [Matrix.mem_unitaryGroup_iff]
    intro h
    have h0 := congr_fun₂ h (Sum.inl 0) (Sum.inl 0)
    simp [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.conjTranspose_smul, smul_smul] at h0
    norm_num at h0

/-- Non-vacuity witness on `Fin 2`: `unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])` contains a
non-identity quaternionic unitary matrix. -/
theorem exists_ne_one_mem_unitary_quaternion :
    ∃ U : Matrix (Fin 2) (Fin 2) ℍ[ℝ],
      U ∈ unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ]) ∧ U ≠ 1 := by
  refine ⟨Matrix.diagonal (fun _ : Fin 2 ↦ (⟨0, 0, 1, 0⟩ : ℍ[ℝ])), ?_, ?_⟩
  · rw [Matrix.diagonal_mem_unitary, Unitary.mem_iff]
    constructor <;> (ext i <;> simp)
  · intro h
    have himJ := congrArg QuaternionAlgebra.imJ (congr_fun₂ h 0 0)
    simp at himJ

/-- Non-vacuity witness on `Fin 2`: there exists a non-identity complex matrix belonging
simultaneously to `Set.range Matrix.quatToComplex`, `Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ`,
and `Matrix.symplecticGroup (Fin 2) ℂ`. -/
theorem exists_ne_one_mem_range_quatToComplex :
    ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ,
      M ∈ Set.range (quatToComplex (m := Fin 2) (n := Fin 2)) ∧
        M ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ ∧
        M ∈ Matrix.symplecticGroup (Fin 2) ℂ ∧ M ≠ 1 := by
  obtain ⟨U, hU, hne⟩ := exists_ne_one_mem_unitary_quaternion
  exact ⟨quatToComplex U, ⟨U, rfl⟩, quatToComplex_mem_unitaryGroup hU,
    quatToComplex_mem_symplecticGroup hU, by simpa [quatToComplex_eq_one] using hne⟩

end Chevalley

end Matrix

end
