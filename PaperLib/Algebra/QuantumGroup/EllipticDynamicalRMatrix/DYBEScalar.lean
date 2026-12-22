/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.EllipticDynamicalRMatrix.Basic

/-!
# Three-Fold Tensor Embeddings, Multiset Fibers, and the Symmetric JMO Braid DYBE

This module develops the three-fold tensor-space embeddings (`dynShift`, `embed12`, `embed13`,
`embed23`, and their spectator-shifted counterparts `embed12Shifted`, `embed13Shifted`,
`embed23Shifted`), multiset fiber preservation for ice-rule operators (`tripleMultiset`,
`multiset_eq_of_ice12`, `multiset_eq_of_ice23`, `triple_mul_eq_zero_of_ne_multiset`), and the
symmetric Jimbo--Miwa--Okado (JMO) braid operators `jmoCheckR ε` ($\varepsilon \in \{\pm 1\}$).

Using the four-term Fay addition identity and the Weierstrass square identity for an arbitrary
`IsOddRiemannTheta θ` over an arbitrary field $K$ (including characteristic $2$), we prove all
two-color and three-color scalar identities and establish the unconditional braid-type dynamical
Yang--Baxter equation `jmoCheckR_braid_dybe` for $\check{R}^{\mathrm{JMO}}_\varepsilon(u, s)$.

## Main declarations

* `EllipticDynamicalRMatrix.dynShift`: elementary dynamical shift $s \mapsto s + e_\mu$ with
  `dynShift_def`, `dynShift_apply`, `dynShift_sub_of_ne`, `dynShift_sub_left`, and
  `dynShift_sub_right`.
* `EllipticDynamicalRMatrix.embed12`, `EllipticDynamicalRMatrix.embed13`,
  `EllipticDynamicalRMatrix.embed23`, `EllipticDynamicalRMatrix.embed12Shifted`,
  `EllipticDynamicalRMatrix.embed13Shifted`, `EllipticDynamicalRMatrix.embed23Shifted`:
  unshifted and spectator-shifted three-fold tensor leg embeddings on
  $K^N \otimes K^N \otimes K^N$.
* `EllipticDynamicalRMatrix.tripleMultiset`, `EllipticDynamicalRMatrix.tripleMultiset_swap12`,
  `EllipticDynamicalRMatrix.tripleMultiset_swap23`,
  `EllipticDynamicalRMatrix.tripleMultiset_eq_same`,
  `EllipticDynamicalRMatrix.tripleMultiset_eq_two`,
  `EllipticDynamicalRMatrix.tripleMultiset_eq_three`,
  `EllipticDynamicalRMatrix.multiset_eq_of_ice12`,
  `EllipticDynamicalRMatrix.multiset_eq_of_ice23`,
  `EllipticDynamicalRMatrix.triple_mul_eq_zero_of_ne_multiset`: multiset fiber classification and
  preservation under ice-rule three-fold embeddings.
* `EllipticDynamicalRMatrix.jmoB`, `EllipticDynamicalRMatrix.jmoC`,
  `EllipticDynamicalRMatrix.jmoCheckR`: symmetric Jimbo--Miwa--Okado braid weights and operator
  $\check{R}^{\mathrm{JMO}}_\varepsilon(u, s)$.
* `EllipticDynamicalRMatrix.jmoCheckR_braid_dybe`: unconditional braid-type dynamical Yang--Baxter
  equation for $\check{R}^{\mathrm{JMO}}_\varepsilon(u, s)$ ($\varepsilon \in \{1, -1\}$).

## References

* Cansu Özdemir, Ilmar Gahramanov, *Algebraic Structures Behind the Yang-Baxterization Process*,
  arXiv:2305.03011 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace EllipticDynamicalRMatrix

/-! ### 1. Dynamical shifts and three-fold tensor-space embeddings -/

section TensorEmbeddings

section ZeroOneOps

variable {K : Type*} [AddCommMonoid K] [One K]

/-- Elementary dynamical shift $s \mapsto s + e_\mu$ on $K^N$, corresponding to the action of
$h^{(l)}$ on the basis vector $v_\mu$. -/
def dynShift {N : ℕ} (s : Fin N → K) (μ : Fin N) : Fin N → K :=
  s + Pi.single μ 1

theorem dynShift_def {N : ℕ} (s : Fin N → K) (μ : Fin N) :
    dynShift s μ = s + Pi.single μ 1 := rfl

@[simp, grind =]
theorem dynShift_apply {N : ℕ} (s : Fin N → K) (μ j : Fin N) :
    dynShift s μ j = s j + if j = μ then 1 else 0 := by
  simp [dynShift_def, Pi.single_apply]

end ZeroOneOps

section RingDynShift

variable {K : Type*} [CommRing K]

/-- Shifting a spectator coordinate $\mu \notin \{a, b\}$ preserves $s_a - s_b$. -/
theorem dynShift_sub_of_ne {N : ℕ} (s : Fin N → K) {μ a b : Fin N}
    (ha : a ≠ μ) (hb : b ≠ μ) :
    dynShift s μ a - dynShift s μ b = s a - s b := by
  simp [dynShift_apply, ha, hb]

/-- Shifting coordinate $a$ increases $s_a - s_b$ by $1$ when $a \neq b$. -/
theorem dynShift_sub_left {N : ℕ} (s : Fin N → K) {a b : Fin N} (hab : a ≠ b) :
    dynShift s a a - dynShift s a b = s a - s b + 1 := by
  simp only [dynShift_apply, ↓reduceIte, hab.symm]
  ring

/-- Shifting coordinate $b$ decreases $s_a - s_b$ by $1$ when $a \neq b$. -/
theorem dynShift_sub_right {N : ℕ} (s : Fin N → K) {a b : Fin N} (hab : a ≠ b) :
    dynShift s b a - dynShift s b b = s a - s b - 1 := by
  simp only [dynShift_apply, ↓reduceIte, hab]
  ring

end RingDynShift

section ZeroEmbeddings

variable {K : Type*} [Zero K]

/-- Embedding $M \mapsto M^{(12)} = M \otimes I$ of an operator on $K^N \otimes K^N$ into the
first two factors of $K^N \otimes K^N \otimes K^N$. -/
def embed12 {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Embedding $M \mapsto M^{(13)}$ into the first and third factors of
$K^N \otimes K^N \otimes K^N$. -/
def embed13 {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0

/-- Embedding $M \mapsto M^{(23)} = I \otimes M$ into the second and third factors of
$K^N \otimes K^N \otimes K^N$. -/
def embed23 {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

/-- Spectator-dependent $(1, 2)$-leg embedding where the third tensor factor $\mu$ indexes a
family $F(\mu)$ acting on factors $(1, 2)$. -/
def embed12Shifted {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p.2.2 = q.2.2 then F p.2.2 (p.1, p.2.1) (q.1, q.2.1) else 0

/-- Spectator-dependent $(1, 3)$-leg embedding where the second tensor factor $\mu$ indexes a
family $F(\mu)$ acting on factors $(1, 3)$. -/
def embed13Shifted {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p.2.1 = q.2.1 then F p.2.1 (p.1, p.2.2) (q.1, q.2.2) else 0

/-- Spectator-dependent $(2, 3)$-leg embedding where the first tensor factor $\mu$ indexes a
family $F(\mu)$ acting on factors $(2, 3)$. -/
def embed23Shifted {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K :=
  Matrix.of fun p q ↦ if p.1 = q.1 then F p.1 (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

theorem embed12_def {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 M = Matrix.of fun p q ↦ if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 :=
  rfl

theorem embed13_def {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 M = Matrix.of fun p q ↦ if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 :=
  rfl

theorem embed23_def {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 M = Matrix.of fun p q ↦ if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 :=
  rfl

theorem embed12Shifted_def {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12Shifted F =
      Matrix.of fun p q ↦ if p.2.2 = q.2.2 then F p.2.2 (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

theorem embed13Shifted_def {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13Shifted F =
      Matrix.of fun p q ↦ if p.2.1 = q.2.1 then F p.2.1 (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

theorem embed23Shifted_def {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23Shifted F =
      Matrix.of fun p q ↦ if p.1 = q.1 then F p.1 (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := rfl

@[simp, grind =]
theorem embed12_apply {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N × Fin N) :
    embed12 M p q = if p.2.2 = q.2.2 then M (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

@[simp, grind =]
theorem embed13_apply {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N × Fin N) :
    embed13 M p q = if p.2.1 = q.2.1 then M (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

@[simp, grind =]
theorem embed23_apply {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N × Fin N) :
    embed23 M p q = if p.1 = q.1 then M (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := rfl

@[simp, grind =]
theorem embed12Shifted_apply {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N × Fin N) :
    embed12Shifted F p q = if p.2.2 = q.2.2 then F p.2.2 (p.1, p.2.1) (q.1, q.2.1) else 0 := rfl

@[simp, grind =]
theorem embed13Shifted_apply {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N × Fin N) :
    embed13Shifted F p q = if p.2.1 = q.2.1 then F p.2.1 (p.1, p.2.2) (q.1, q.2.2) else 0 := rfl

@[simp, grind =]
theorem embed23Shifted_apply {N : ℕ} (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (p q : Fin N × Fin N × Fin N) :
    embed23Shifted F p q = if p.1 = q.1 then F p.1 (p.2.1, p.2.2) (q.2.1, q.2.2) else 0 := rfl

end ZeroEmbeddings

section SemiringEmbeddings

variable {K : Type*} [Semiring K]

@[simp, grind =]
theorem embed12_smul {N : ℕ} (c : K) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12 (c • M) = c • embed12 M := by
  ext p q; simp only [embed12_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp, grind =]
theorem embed13_smul {N : ℕ} (c : K) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13 (c • M) = c • embed13 M := by
  ext p q; simp only [embed13_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp, grind =]
theorem embed23_smul {N : ℕ} (c : K) (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23 (c • M) = c • embed23 M := by
  ext p q; simp only [embed23_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp]
theorem embed12Shifted_smul {N : ℕ} (c : K)
    (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed12Shifted (fun μ ↦ c • F μ) = c • embed12Shifted F := by
  ext p q; simp only [embed12Shifted_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp]
theorem embed13Shifted_smul {N : ℕ} (c : K)
    (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed13Shifted (fun μ ↦ c • F μ) = c • embed13Shifted F := by
  ext p q; simp only [embed13Shifted_apply, Matrix.smul_apply]; split_ifs <;> simp

@[simp]
theorem embed23Shifted_smul {N : ℕ} (c : K)
    (F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K) :
    embed23Shifted (fun μ ↦ c • F μ) = c • embed23Shifted F := by
  ext p q; simp only [embed23Shifted_apply, Matrix.smul_apply]; split_ifs <;> simp

end SemiringEmbeddings

end TensorEmbeddings

/-! ### 2. Multiset fibers and ice-rule sum reductions -/

section MultisetFibers

/-- Underlying unordered triple `{p.1, p.2.1, p.2.2}` of basis colors in
$(\mathrm{Fin}\,N)^3$. -/
def tripleMultiset {N : ℕ} (p : Fin N × Fin N × Fin N) : Multiset (Fin N) :=
  {p.1, p.2.1, p.2.2}

theorem tripleMultiset_def {N : ℕ} (p : Fin N × Fin N × Fin N) :
    tripleMultiset p = {p.1, p.2.1, p.2.2} := rfl

@[simp, grind =]
theorem tripleMultiset_mem_iff {N : ℕ} {a b c z : Fin N} :
    z ∈ tripleMultiset (a, b, c) ↔ z = a ∨ z = b ∨ z = c := by
  simp [tripleMultiset_def]

/-- Swapping the first two coordinates preserves `tripleMultiset`. -/
theorem tripleMultiset_swap12 {N : ℕ} (a b c : Fin N) :
    tripleMultiset (a, b, c) = tripleMultiset (b, a, c) := by
  simp only [tripleMultiset_def, Multiset.insert_eq_cons]
  rw [Multiset.cons_swap]

/-- Swapping the last two coordinates preserves `tripleMultiset`. -/
theorem tripleMultiset_swap23 {N : ℕ} (a b c : Fin N) :
    tripleMultiset (a, b, c) = tripleMultiset (a, c, b) := by
  simp only [tripleMultiset_def, Multiset.insert_eq_cons]
  exact congrArg (a ::ₘ ·) (Multiset.cons_swap b c 0)

/-- Classification of the monochromatic fiber `{a, a, a}`. -/
theorem tripleMultiset_eq_same {N : ℕ} {a d e f : Fin N}
    (h : tripleMultiset (a, a, a) = tripleMultiset (d, e, f)) :
    d = a ∧ e = a ∧ f = a := by
  have hmem : ∀ z, z ∈ tripleMultiset (d, e, f) → z = a := fun z hz ↦ by
    rw [← h, tripleMultiset_mem_iff] at hz
    rcases hz with rfl | rfl | rfl <;> rfl
  exact ⟨hmem d (by simp), hmem e (by simp), hmem f (by simp)⟩

/-- Classification of the two-color fiber `{x, x, y}` for `x ≠ y`. -/
theorem tripleMultiset_eq_two {N : ℕ} {x y d e f : Fin N} (hxy : x ≠ y)
    (h : tripleMultiset (x, x, y) = tripleMultiset (d, e, f)) :
    (d = x ∧ e = x ∧ f = y) ∨ (d = x ∧ e = y ∧ f = x) ∨ (d = y ∧ e = x ∧ f = x) := by
  have hcnt : Multiset.count x (tripleMultiset (d, e, f)) = 2 := by
    rw [← h]; simp [tripleMultiset_def, hxy]
  have hmem : ∀ z, z ∈ tripleMultiset (d, e, f) → z = x ∨ z = y := fun z hz ↦ by
    rw [← h, tripleMultiset_mem_iff] at hz
    rcases hz with rfl | rfl | rfl <;> simp
  rcases hmem d (by simp) with hd | hd <;>
    rcases hmem e (by simp) with he | he <;>
    rcases hmem f (by simp) with hf | hf
  all_goals
    rw [hd, he, hf] at hcnt ⊢
    first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
    | simp [tripleMultiset_def, hxy] at hcnt

/-- Classification of the three-distinct-color fiber `{a, b, c}`. -/
theorem tripleMultiset_eq_three {N : ℕ} {a b c d e f : Fin N}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : tripleMultiset (a, b, c) = tripleMultiset (d, e, f)) :
    (d = a ∧ e = b ∧ f = c) ∨ (d = a ∧ e = c ∧ f = b) ∨
      (d = b ∧ e = a ∧ f = c) ∨ (d = b ∧ e = c ∧ f = a) ∨
      (d = c ∧ e = a ∧ f = b) ∨ (d = c ∧ e = b ∧ f = a) := by
  have hca : Multiset.count a (tripleMultiset (d, e, f)) = 1 := by
    rw [← h]; simp [tripleMultiset_def, hab, hac]
  have hcb : Multiset.count b (tripleMultiset (d, e, f)) = 1 := by
    rw [← h]; simp [tripleMultiset_def, hab.symm, hbc]
  have hmem : ∀ z, z ∈ tripleMultiset (d, e, f) → z = a ∨ z = b ∨ z = c := fun z hz ↦ by
    rw [← h, tripleMultiset_mem_iff] at hz; exact hz
  rcases hmem d (by simp) with hd | hd | hd <;>
    rcases hmem e (by simp) with he | he | he <;>
    rcases hmem f (by simp) with hf | hf | hf
  all_goals
    rw [hd, he, hf] at hca hcb ⊢
    first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
    | (solve | simp [tripleMultiset_def, hab, hac] at hca)
    | simp [tripleMultiset_def, hab.symm, hbc] at hcb

section IceMultiset

variable {K : Type*} [Zero K]

/-- An ice-rule operator embedded on legs $(1, 2)$ preserves `tripleMultiset`. -/
theorem multiset_eq_of_ice12 {N : ℕ} {M : Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hM : ∀ p q, p ≠ q → p ≠ q.swap → M p q = 0) {p q : Fin N × Fin N × Fin N}
    (h : embed12 M p q ≠ 0) : tripleMultiset p = tripleMultiset q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩
  simp only [embed12_apply] at h
  split_ifs at h with hcf
  · subst hcf
    by_cases h1 : (a, b) = (d, e)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
    · by_cases h2 : (a, b) = (e, d)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact tripleMultiset_swap12 a b c
      · exact (h (hM _ _ h1 h2)).elim
  · exact (h rfl).elim

/-- A spectator-shifted ice-rule operator embedded on legs $(2, 3)$ preserves `tripleMultiset`. -/
theorem multiset_eq_of_ice23 {N : ℕ}
    {F : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K}
    (hF : ∀ μ p q, p ≠ q → p ≠ q.swap → F μ p q = 0) {p q : Fin N × Fin N × Fin N}
    (h : embed23Shifted F p q ≠ 0) : tripleMultiset p = tripleMultiset q := by
  rcases p with ⟨a, b, c⟩; rcases q with ⟨d, e, f⟩
  simp only [embed23Shifted_apply] at h
  split_ifs at h with had
  · subst had
    by_cases h1 : (b, c) = (e, f)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
    · by_cases h2 : (b, c) = (f, e)
      · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact tripleMultiset_swap23 a b c
      · exact (h (hF a _ _ h1 h2)).elim
  · exact (h rfl).elim

end IceMultiset

section IceProduct

variable {K : Type*} [Semiring K]

/-- A triple product of multiset-preserving matrices vanishes between distinct multiset fibers. -/
theorem triple_mul_eq_zero_of_ne_multiset {N : ℕ}
    (A B C : Matrix (Fin N × Fin N × Fin N) (Fin N × Fin N × Fin N) K)
    (hA : ∀ p q, A p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    (hB : ∀ p q, B p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    (hC : ∀ p q, C p q ≠ 0 → tripleMultiset p = tripleMultiset q)
    {p0 q0 : Fin N × Fin N × Fin N} (hfib : tripleMultiset p0 ≠ tripleMultiset q0) :
    (A * B * C) p0 q0 = 0 := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun r2 _ ↦ Finset.sum_eq_zero fun r1 _ ↦ ?_
  by_contra hnz
  have h1 : A p0 r1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h2 : B r1 r2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hnz)
  have h3 : C r2 q0 ≠ 0 := right_ne_zero_of_mul hnz
  exact hfib ((hA _ _ h1).trans ((hB _ _ h2).trans (hC _ _ h3)))

end IceProduct

section IceSumCollapse

variable {K : Type*} [CommRing K]

private theorem mul_23_12_23_apply {N : ℕ}
    (F1 F3 : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (M2 : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (a b c d e f : Fin N) :
    (embed23Shifted F1 * embed12 M2 * embed23Shifted F3) (a, b, c) (d, e, f) =
      ∑ p2 : Fin N, ∑ p3 : Fin N, ∑ q2 : Fin N,
        F1 a (b, c) (p2, p3) * M2 (a, p2) (d, q2) * F3 d (q2, p3) (e, f) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · have step : ∀ q2 q3 : Fin N,
        (∑ p1 : Fin N, ∑ p2 : Fin N, ∑ p3 : Fin N,
          embed23Shifted F1 (a, b, c) (p1, p2, p3) * embed12 M2 (p1, p2, p3) (d, q2, q3)) *
          embed23Shifted F3 (d, q2, q3) (d, e, f) =
        ∑ p2 : Fin N, F1 a (b, c) (p2, q3) * M2 (a, p2) (d, q2) * F3 d (q2, q3) (e, f) := by
      intro q2 q3
      rw [Finset.sum_eq_single a]
      · simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p2 _ ↦ ?_
        rw [Finset.sum_eq_single q3]
        · simp [embed23Shifted_apply, embed12_apply]
        · intro p3 _ hp3; simp [embed12_apply, hp3]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro p1 _ hp1
        refine Finset.sum_eq_zero fun p2 _ ↦ Finset.sum_eq_zero fun p3 _ ↦ ?_
        simp [embed23Shifted_apply, hp1.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    calc
      ∑ q2 : Fin N, ∑ q3 : Fin N,
          (∑ p1 : Fin N, ∑ p2 : Fin N, ∑ p3 : Fin N,
            embed23Shifted F1 (a, b, c) (p1, p2, p3) * embed12 M2 (p1, p2, p3) (d, q2, q3)) *
            embed23Shifted F3 (d, q2, q3) (d, e, f)
        = ∑ q2 : Fin N, ∑ q3 : Fin N, ∑ p2 : Fin N,
            F1 a (b, c) (p2, q3) * M2 (a, p2) (d, q2) * F3 d (q2, q3) (e, f) :=
          Finset.sum_congr rfl fun q2 _ ↦ Finset.sum_congr rfl fun q3 _ ↦ step q2 q3
      _ = ∑ q2 : Fin N, ∑ p2 : Fin N, ∑ q3 : Fin N,
            F1 a (b, c) (p2, q3) * M2 (a, p2) (d, q2) * F3 d (q2, q3) (e, f) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p2 : Fin N, ∑ q2 : Fin N, ∑ q3 : Fin N,
            F1 a (b, c) (p2, q3) * M2 (a, p2) (d, q2) * F3 d (q2, q3) (e, f) :=
          Finset.sum_comm
      _ = ∑ p2 : Fin N, ∑ p3 : Fin N, ∑ q2 : Fin N,
            F1 a (b, c) (p2, p3) * M2 (a, p2) (d, q2) * F3 d (q2, p3) (e, f) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  · intro q1 _ hq1
    refine Finset.sum_eq_zero fun q2 _ ↦ Finset.sum_eq_zero fun q3 _ ↦ ?_
    simp [embed23Shifted_apply, hq1]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem mul_12_23_12_apply {N : ℕ}
    (M1 M3 : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (F2 : Fin N → Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (a b c d e f : Fin N) :
    (embed12 M1 * embed23Shifted F2 * embed12 M3) (a, b, c) (d, e, f) =
      ∑ p1 : Fin N, ∑ p2 : Fin N, ∑ q2 : Fin N,
        M1 (a, b) (p1, p2) * F2 p1 (p2, c) (q2, f) * M3 (p1, q2) (d, e) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have step : ∀ p1 q2 : Fin N,
      ∑ q3 : Fin N, (∑ r1 : Fin N, ∑ p2 : Fin N, ∑ p3 : Fin N,
          embed12 M1 (a, b, c) (r1, p2, p3) * embed23Shifted F2 (r1, p2, p3) (p1, q2, q3)) *
        embed12 M3 (p1, q2, q3) (d, e, f) =
      ∑ p2 : Fin N, M1 (a, b) (p1, p2) * F2 p1 (p2, c) (q2, f) * M3 (p1, q2) (d, e) := by
    intro p1 q2
    rw [Finset.sum_eq_single f]
    · rw [Finset.sum_eq_single p1]
      · simp only [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p2 _ ↦ ?_
        rw [Finset.sum_eq_single c]
        · simp [embed12_apply, embed23Shifted_apply]
        · intro p3 _ hp3; simp [embed12_apply, hp3.symm]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r1 _ hr1
        refine Finset.sum_eq_zero fun p2 _ ↦ Finset.sum_eq_zero fun p3 _ ↦ ?_
        simp [embed23Shifted_apply, hr1]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro q3 _ hq3; simp [embed12_apply, hq3]
    · intro h; exact (h (Finset.mem_univ _)).elim
  trans (∑ p1 : Fin N, ∑ q2 : Fin N, ∑ p2 : Fin N,
      M1 (a, b) (p1, p2) * F2 p1 (p2, c) (q2, f) * M3 (p1, q2) (d, e))
  · refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_congr rfl fun q2 _ ↦ step p1 q2
  · refine Finset.sum_congr rfl fun p1 _ ↦ Finset.sum_comm

/-- Collapse a double sum over an ice-rule matrix `M` applied to `(i, j)`. -/
private theorem sum_ice_pair {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hM : ∀ p q, p ≠ q → p ≠ q.swap → M p q = 0)
    (i j : Fin N) (g : Fin N → Fin N → K) :
    (∑ x : Fin N, ∑ y : Fin N, M (i, j) (x, y) * g x y) =
      if i = j then M (i, i) (i, i) * g i i
      else M (i, j) (i, j) * g i j + M (i, j) (j, i) * g j i := by
  have hzero : ∀ x y : Fin N, (x, y) ≠ (i, j) → (x, y) ≠ (j, i) → M (i, j) (x, y) * g x y = 0 :=
    fun x y h1 h2 ↦ by
      rw [hM (i, j) (x, y) (Ne.symm h1) (fun h ↦ h2 (by rw [← Prod.swap_swap (x, y), ← h]; rfl)),
        zero_mul]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · intro y _ hy; exact hzero i y (fun h ↦ hy (congrArg Prod.snd h))
          (fun h ↦ hy (congrArg Prod.snd h))
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ hzero x y (fun h ↦ hx (congrArg Prod.fst h))
        (fun h ↦ hx (congrArg Prod.fst h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hij, Finset.sum_eq_add i j hij]
    · congr 1
      · rw [Finset.sum_eq_single j]
        · intro y _ hy; exact hzero i y (fun h ↦ hy (congrArg Prod.snd h))
            (fun h ↦ hij (congrArg Prod.fst h))
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single i]
        · intro y _ hy; exact hzero j y (fun h ↦ hij (congrArg Prod.fst h).symm)
            (fun h ↦ hy (congrArg Prod.snd h))
        · intro h; exact (h (Finset.mem_univ _)).elim
    · intro x _ hx
      exact Finset.sum_eq_zero fun y _ ↦ hzero x y (fun h ↦ hx.1 (congrArg Prod.fst h))
        (fun h ↦ hx.2 (congrArg Prod.fst h))
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Collapse a single sum over the second output index of an ice-rule matrix. -/
private theorem sum_ice_snd {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hM : ∀ p q, p ≠ q → p ≠ q.swap → M p q = 0)
    (i j k : Fin N) (g : Fin N → K) :
    (∑ y : Fin N, M (i, j) (k, y) * g y) =
      if k = i then M (i, j) (i, j) * g j
      else if k = j then M (i, j) (j, i) * g i
      else 0 := by
  by_cases hki : k = i
  · subst hki
    rw [ite_eq_left rfl, Finset.sum_eq_single j]
    · intro y _ hy
      have h1 : (k, j) ≠ (k, y) := fun h ↦ hy (congrArg Prod.snd h).symm
      have h2 : (k, j) ≠ (k, y).swap := fun h ↦ hy (by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
      rw [hM _ _ h1 h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hki]
    by_cases hkj : k = j
    · subst hkj
      rw [ite_eq_left rfl, Finset.sum_eq_single i]
      · intro y _ hy
        have h1 : (i, k) ≠ (k, y) := fun h ↦ hki (congrArg Prod.fst h).symm
        have h2 : (i, k) ≠ (k, y).swap := fun h ↦ hy (congrArg Prod.fst h).symm
        rw [hM _ _ h1 h2, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hkj]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have h1 : (i, j) ≠ (k, y) := fun h ↦ hki (congrArg Prod.fst h).symm
      have h2 : (i, j) ≠ (k, y).swap := fun h ↦ hkj (congrArg Prod.snd h).symm
      rw [hM _ _ h1 h2, zero_mul]

/-- Collapse a single sum over the first output index of an ice-rule matrix. -/
private theorem sum_ice_fst {N : ℕ} (M : Matrix (Fin N × Fin N) (Fin N × Fin N) K)
    (hM : ∀ p q, p ≠ q → p ≠ q.swap → M p q = 0)
    (i j l : Fin N) (g : Fin N → K) :
    (∑ x : Fin N, M (i, j) (x, l) * g x) =
      if l = j then M (i, j) (i, j) * g i
      else if l = i then M (i, j) (j, i) * g j
      else 0 := by
  by_cases hlj : l = j
  · subst hlj
    rw [ite_eq_left rfl, Finset.sum_eq_single i]
    · intro x _ hx
      have h1 : (i, l) ≠ (x, l) := fun h ↦ hx (congrArg Prod.fst h).symm
      have h2 : (i, l) ≠ (x, l).swap := fun h ↦ hx (by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
      rw [hM _ _ h1 h2, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hlj]
    by_cases hli : l = i
    · subst hli
      rw [ite_eq_left rfl, Finset.sum_eq_single j]
      · intro x _ hx
        have h1 : (l, j) ≠ (x, l) := fun h ↦ hlj (congrArg Prod.snd h).symm
        have h2 : (l, j) ≠ (x, l).swap := fun h ↦ hx (congrArg Prod.snd h).symm
        rw [hM _ _ h1 h2, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right hli]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have h1 : (i, j) ≠ (x, l) := fun h ↦ hlj (congrArg Prod.snd h).symm
      have h2 : (i, j) ≠ (x, l).swap := fun h ↦ hli (congrArg Prod.fst h).symm
      rw [hM _ _ h1 h2, zero_mul]

end IceSumCollapse

end MultisetFibers

/-! ### 3. Symmetric JMO braid operators and unconditional braid DYBE -/

section JmoModel

variable {K : Type*} [Field K]

/-- Symmetric Jimbo--Miwa--Okado off-diagonal braid weight
$B_\varepsilon(u, t) = \frac{\theta(u)\,\theta(t + \varepsilon)}{\theta(u + 1)\,\theta(t)}$
for $\varepsilon \in \{\pm 1\}$. -/
def jmoB (ε : K) (θ : K → K) (u t : K) : K :=
  θ u * θ (t + ε) / (θ (u + 1) * θ t)

/-- Symmetric Jimbo--Miwa--Okado diagonal braid weight
$C(u, t) = \frac{\theta(1)\,\theta(t + u)}{\theta(u + 1)\,\theta(t)}$. -/
def jmoC (θ : K → K) (u t : K) : K :=
  θ 1 * θ (t + u) / (θ (u + 1) * θ t)

/-- Symmetric Jimbo--Miwa--Okado braid matrix $\check{R}^{\mathrm{JMO}}_\varepsilon(u, s)$
with no ordering case split on basis indices. -/
def jmoCheckR (ε : K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  Matrix.of fun p q ↦
    if p = q then
      if p.1 = p.2 then 1 else jmoC θ u (s p.2 - s p.1)
    else if p = q.swap then
      jmoB ε θ u (s p.2 - s p.1)
    else 0

theorem jmoB_def (ε : K) (θ : K → K) (u t : K) :
    jmoB ε θ u t = θ u * θ (t + ε) / (θ (u + 1) * θ t) := rfl

theorem jmoC_def (θ : K → K) (u t : K) :
    jmoC θ u t = θ 1 * θ (t + u) / (θ (u + 1) * θ t) := rfl

theorem jmoCheckR_def (ε : K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K) :
    jmoCheckR ε θ N u s =
      Matrix.of fun p q ↦
        if p = q then
          if p.1 = p.2 then 1 else jmoC θ u (s p.2 - s p.1)
        else if p = q.swap then
          jmoB ε θ u (s p.2 - s p.1)
        else 0 := rfl

@[simp, grind =]
theorem jmoCheckR_apply_same (ε : K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    (a : Fin N) :
    jmoCheckR ε θ N u s (a, a) (a, a) = 1 := by
  simp [jmoCheckR_def]

theorem jmoCheckR_apply_diag (ε : K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {a b : Fin N} (hab : a ≠ b) :
    jmoCheckR ε θ N u s (a, b) (a, b) = jmoC θ u (s b - s a) := by
  simp [jmoCheckR_def, hab]

theorem jmoCheckR_apply_swap (ε : K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {a b : Fin N} (hab : a ≠ b) :
    jmoCheckR ε θ N u s (a, b) (b, a) = jmoB ε θ u (s b - s a) := by
  have hne : (a, b) ≠ (b, a) := fun h ↦ hab (congrArg Prod.fst h)
  simp [jmoCheckR_def, hne]

theorem jmoCheckR_apply_eq_zero (ε : K) (θ : K → K) (N : ℕ) (u : K) (s : Fin N → K)
    {p q : Fin N × Fin N} (h1 : p ≠ q) (h2 : p ≠ q.swap) :
    jmoCheckR ε θ N u s p q = 0 := by
  simp [jmoCheckR_def, h1, h2]

section JmoScalarIdentities

variable {θ : K → K} [hθ : IsOddRiemannTheta θ]

private theorem jmoB_mul_jmoB_neg {ε : K} (hε : ε = 1 ∨ ε = -1) (u v t : K) :
    jmoB ε θ u t * jmoB ε θ v (-t) =
      θ u * θ v * θ (t + 1) * θ (t - 1) / (θ (u + 1) * θ (v + 1) * θ t ^ 2) := by
  simp only [jmoB_def]
  rcases hε with rfl | rfl
  · have e1 : -t + 1 = -(t - 1) := by ring
    rw [e1, hθ.neg, hθ.neg]; ring
  · have e1 : -t + -1 = -(t + 1) := by ring
    have e2 : t + -1 = t - 1 := by ring
    rw [e1, e2, hθ.neg, hθ.neg]; ring

/-- Swap-12 scalar identity in the three-distinct-colors sector. -/
private theorem jmo_three_swap12 {ε u v x1 x2 : K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hx1 : θ x1 ≠ 0) (hx2 : θ x2 ≠ 0) (hx12 : θ (x1 + x2) ≠ 0) :
    jmoC θ u x2 * jmoB ε θ (u + v) x1 * jmoC θ v (x1 + x2) =
      jmoB ε θ v x1 * jmoC θ (u + v) (x1 + x2) * jmoC θ u (-x1) +
        jmoC θ v x1 * jmoC θ (u + v) x2 * jmoB ε θ u x1 := by
  simp only [jmoB_def, jmoC_def]
  have e1 : -x1 + u = -(x1 - u) := by ring
  rw [e1, hθ.neg, hθ.neg]
  have hf := IsOddRiemannTheta.fay θ u v x1 x2
  have e2 : x1 + x2 + u + v = x1 + x2 + (u + v) := by ring
  have e3 : x2 + u + v = x2 + (u + v) := by ring
  rw [e2, e3] at hf
  field_simp [hu, hv, huv, hx1, hx2, hx12]
  linear_combination θ 1 ^ 2 * θ (x1 + ε) * hf

/-- Diagonal scalar identity in the three-distinct-colors sector. -/
private theorem jmo_three_diag {ε u v x1 x2 : K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hx1 : θ x1 ≠ 0) (hx2 : θ x2 ≠ 0) (hx12 : θ (x1 + x2) ≠ 0) :
    jmoC θ u x2 * jmoC θ (u + v) x1 * jmoC θ v x2 +
        jmoB ε θ u x2 * jmoC θ (u + v) (x1 + x2) * jmoB ε θ v (-x2) =
      jmoC θ v x1 * jmoC θ (u + v) x2 * jmoC θ u x1 +
        jmoB ε θ v x1 * jmoC θ (u + v) (x1 + x2) * jmoB ε θ u (-x1) := by
  have hb2 : jmoB ε θ u x2 * jmoC θ (u + v) (x1 + x2) * jmoB ε θ v (-x2) =
      (jmoB ε θ u x2 * jmoB ε θ v (-x2)) * jmoC θ (u + v) (x1 + x2) := by ring
  have hb1 : jmoB ε θ v x1 * jmoC θ (u + v) (x1 + x2) * jmoB ε θ u (-x1) =
      (jmoB ε θ v x1 * jmoB ε θ u (-x1)) * jmoC θ (u + v) (x1 + x2) := by ring
  rw [hb2, hb1, jmoB_mul_jmoB_neg hε, jmoB_mul_jmoB_neg hε]
  simp only [jmoC_def]
  have hw := IsOddRiemannTheta.weierstrass_sq θ x1 1 x2
  have ew : 1 - x2 = -(x2 - 1) := by ring
  have ew2 : 1 + x2 = x2 + 1 := add_comm 1 x2
  rw [ew, ew2, hθ.neg] at hw
  have hf := IsOddRiemannTheta.fay θ x2 v x1 u
  have ef2 : u + x2 = x2 + u := add_comm u x2
  have ef3 : x1 + u + v = x1 + (u + v) := by ring
  have ef4 : x1 + u + x2 + v = x1 + x2 + (u + v) := by ring
  have ef5 : x2 + u + v = x2 + (u + v) := by ring
  rw [ef2, ef3, ef4, ef5] at hf
  field_simp [hu, hv, huv, hx1, hx2, hx12]
  linear_combination
    -θ 1 * θ u * θ v * θ (x1 + x2 + (u + v)) * hw +
      θ 1 ^ 3 * θ (x1 + x2) * hf

/-- `(1, 2)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_12 {ε u v t : K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoC θ u (t - 1) * jmoB ε θ v (t - 1) +
        jmoB ε θ u (t - 1) * jmoC θ (u + v) t * jmoC θ v (-(t - 1)) =
      jmoB ε θ (u + v) (t - 1) * jmoC θ u t := by
  simp only [jmoB_def, jmoC_def]
  have e1 : -(t - 1) + v = -(t - 1 - v) := by ring
  rw [e1, hθ.neg, hθ.neg]
  have hf := IsOddRiemannTheta.fay θ v u (t - 1) 1
  have e2 : v + u = u + v := add_comm v u
  have e3 : 1 + v = v + 1 := add_comm 1 v
  have e4 : t - 1 + 1 + u = t + u := by ring
  have e5 : t - 1 + 1 + v + u = t + (u + v) := by ring
  have e6 : t - 1 + 1 = t := by ring
  have e7 : v + 1 + u = u + v + 1 := by ring
  rw [e2, e3, e4, e5, e6, e7] at hf
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination -θ 1 * θ (t - 1 + ε) * hf

/-- `(2, 1)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_21 {ε u v t : K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoB ε θ u (-(t - 1)) * jmoC θ v (t - 1) +
        jmoC θ u (-(t - 1)) * jmoC θ (u + v) t * jmoB ε θ v (-(t - 1)) =
      jmoC θ v t * jmoB ε θ (u + v) (-(t - 1)) := by
  simp only [jmoB_def, jmoC_def]
  have e1 : -(t - 1) + u = -(t - 1 - u) := by ring
  rw [e1, hθ.neg, hθ.neg]
  have hf := IsOddRiemannTheta.fay θ u v (t - 1) 1
  have e3 : 1 + u = u + 1 := add_comm 1 u
  have e4 : t - 1 + 1 + v = t + v := by ring
  have e5 : t - 1 + 1 + u + v = t + (u + v) := by ring
  have e6 : t - 1 + 1 = t := by ring
  have e7 : u + 1 + v = u + v + 1 := by ring
  rw [e3, e4, e5, e6, e7] at hf
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination θ 1 * θ (-(t - 1) + ε) * hf

/-- `(2, 3)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_23 {ε u v t : K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoC θ u (-(t - 1)) * jmoB ε θ (u + v) t =
      jmoC θ v t * jmoC θ (u + v) (-(t - 1)) * jmoB ε θ u t +
        jmoB ε θ v t * jmoC θ u (-t) := by
  simp only [jmoB_def, jmoC_def]
  have e1 : -(t - 1) + u = -(t - 1 - u) := by ring
  have e2 : -(t - 1) + (u + v) = -(t - 1 - (u + v)) := by ring
  have e3 : -t + u = -(t - u) := by ring
  rw [e1, e2, e3, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg]
  have hf := IsOddRiemannTheta.fay θ v u (-t) 1
  have f1 : v + u = u + v := add_comm v u
  have f2 : 1 + v = v + 1 := add_comm 1 v
  have f3 : -t + 1 + u = -(t - 1 - u) := by ring
  have f4 : -t - v = -(t + v) := by ring
  have f5 : -t + 1 + v + u = -(t - 1 - (u + v)) := by ring
  have f6 : -t + 1 = -(t - 1) := by ring
  have f7 : -t + u = -(t - u) := by ring
  have f8 : v + 1 + u = u + v + 1 := by ring
  rw [f1, f2, f3, f4, f5, f6, f7, f8, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg] at hf
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination θ 1 * θ (t + ε) * hf

/-- `(3, 2)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_32 {ε u v t : K}
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoB ε θ (u + v) (-t) * jmoC θ v (-(t - 1)) =
      jmoB ε θ v (-t) * jmoC θ (u + v) (-(t - 1)) * jmoC θ u t +
        jmoC θ v (-t) * jmoB ε θ u (-t) := by
  simp only [jmoB_def, jmoC_def]
  have e1 : -(t - 1) + v = -(t - 1 - v) := by ring
  have e2 : -(t - 1) + (u + v) = -(t - 1 - (u + v)) := by ring
  have e3 : -t + v = -(t - v) := by ring
  rw [e1, e2, e3, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg]
  have hf := IsOddRiemannTheta.fay θ u v (-t) 1
  have f2 : 1 + u = u + 1 := add_comm 1 u
  have f3 : -t + 1 + v = -(t - 1 - v) := by ring
  have f4 : -t - u = -(t + u) := by ring
  have f5 : -t + 1 + u + v = -(t - 1 - (u + v)) := by ring
  have f6 : -t + 1 = -(t - 1) := by ring
  have f7 : -t + v = -(t - v) := by ring
  have f8 : u + 1 + v = u + v + 1 := by ring
  rw [f2, f3, f4, f5, f6, f7, f8, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg] at hf
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination -θ 1 * θ (-t + ε) * hf

/-- `(1, 1)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_11 {ε u v t : K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoC θ u (t - 1) * jmoC θ v (t - 1) +
        jmoB ε θ u (t - 1) * jmoC θ (u + v) t * jmoB ε θ v (-(t - 1)) =
      jmoC θ (u + v) (t - 1) := by
  have hb : jmoB ε θ u (t - 1) * jmoC θ (u + v) t * jmoB ε θ v (-(t - 1)) =
      (jmoB ε θ u (t - 1) * jmoB ε θ v (-(t - 1))) * jmoC θ (u + v) t := by ring
  rw [hb, jmoB_mul_jmoB_neg hε]
  simp only [jmoC_def]
  have e1 : t - 1 + 1 = t := by ring
  have e2 : t - 1 - 1 = t - 2 := by ring
  rw [e1, e2]
  have hf := IsOddRiemannTheta.fay θ 1 u (t - 1) v
  have f1 : 1 + u = u + 1 := add_comm 1 u
  have f3 : t - 1 + v + u = t - 1 + (u + v) := by ring
  have f4 : t - 1 - 1 = t - 2 := by ring
  have f5 : t - 1 + v + 1 + u = t + (u + v) := by ring
  have f6 : v + 1 + u = u + v + 1 := by ring
  rw [f1, f3, f4, f5, f6] at hf
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination -θ 1 * hf

/-- `(3, 3)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_33 {ε u v t : K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoC θ (u + v) (-t) =
      jmoC θ v (-t) * jmoC θ u (-t) +
        jmoB ε θ v (-t) * jmoC θ (u + v) (-(t - 1)) * jmoB ε θ u t := by
  have hb : jmoB ε θ v (-t) * jmoC θ (u + v) (-(t - 1)) * jmoB ε θ u t =
      (jmoB ε θ u t * jmoB ε θ v (-t)) * jmoC θ (u + v) (-(t - 1)) := by ring
  rw [hb, jmoB_mul_jmoB_neg hε]
  simp only [jmoC_def]
  have e1 : -t + (u + v) = -(t - (u + v)) := by ring
  have e2 : -t + v = -(t - v) := by ring
  have e3 : -t + u = -(t - u) := by ring
  have e4 : -(t - 1) + (u + v) = -(t - 1 - (u + v)) := by ring
  rw [e1, e2, e3, e4, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg]
  have hf := IsOddRiemannTheta.fay θ 1 u (-t) v
  have f1 : 1 + u = u + 1 := add_comm 1 u
  have f3 : -t + v + u = -(t - (u + v)) := by ring
  have f4 : -t - 1 = -(t + 1) := by ring
  have f5 : -t + v + 1 + u = -(t - 1 - (u + v)) := by ring
  have f6 : -t + v = -(t - v) := by ring
  have f7 : -t + u = -(t - u) := by ring
  have f8 : v + 1 + u = u + v + 1 := by ring
  rw [f1, f3, f4, f5, f6, f7, f8, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg, hθ.neg] at hf
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination θ 1 * hf

/-- `(2, 2)` scalar identity in the two-color `{x, x, y}` sector. -/
private theorem jmo_two_22 {ε u v t : K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (ht : θ t ≠ 0) (ht1 : θ (t - 1) ≠ 0) :
    jmoC θ u (-(t - 1)) * jmoC θ (u + v) t * jmoC θ v (-(t - 1)) +
        jmoB ε θ u (-(t - 1)) * jmoB ε θ v (t - 1) =
      jmoC θ v t * jmoC θ (u + v) (-(t - 1)) * jmoC θ u t +
        jmoB ε θ v t * jmoB ε θ u (-t) := by
  have hb1 : jmoB ε θ u (-(t - 1)) * jmoB ε θ v (t - 1) =
      jmoB ε θ v (t - 1) * jmoB ε θ u (-(t - 1)) := mul_comm _ _
  rw [hb1, jmoB_mul_jmoB_neg hε, jmoB_mul_jmoB_neg hε]
  simp only [jmoC_def]
  have e1 : t - 1 + 1 = t := by ring
  have e2 : t - 1 - 1 = t - 2 := by ring
  have e3 : -(t - 1) + u = -(t - 1 - u) := by ring
  have e4 : -(t - 1) + v = -(t - 1 - v) := by ring
  have e5 : -(t - 1) + (u + v) = -(t - 1 - (u + v)) := by ring
  rw [e1, e2, e3, e4, e5, hθ.neg, hθ.neg, hθ.neg, hθ.neg]
  have hf1 := IsOddRiemannTheta.fay θ (t - 1) 1 t (-1)
  have g1 : t - 1 + 1 = t := by ring
  have g2 : -1 + (t - 1) = t - 2 := by ring
  have g3 : t + -1 + 1 = t := by ring
  have g4 : t - (t - 1) = 1 := by ring
  have g5 : t + -1 + (t - 1) + 1 = 2 * t - 1 := by ring
  have g6 : t + -1 = t - 1 := by ring
  have g7 : t - 2 + 1 = t - 1 := by ring
  rw [g1, g2, g3, g4, g5, g6, g7, hθ.neg] at hf1
  have hf2 := IsOddRiemannTheta.fay θ (1 - t) u t v
  have k1 : 1 - t + u = -(t - 1 - u) := by ring
  have k7 : v + (1 - t) + u = -(t - 1 - (u + v)) := by ring
  have k2 : v + (1 - t) = -(t - 1 - v) := by ring
  have k3 : t + v + u = t + (u + v) := by ring
  have k4 : t - (1 - t) = 2 * t - 1 := by ring
  have k5 : t + v + (1 - t) + u = u + v + 1 := by ring
  have k6 : 1 - t = -(t - 1) := by ring
  rw [k1, k7, k2, k3, k4, k5, k6, hθ.neg, hθ.neg, hθ.neg, hθ.neg] at hf2
  field_simp [hu, hv, huv, ht, ht1]
  linear_combination
    θ u * θ v * θ (u + v + 1) * hf1 + θ 1 ^ 3 * hf2

end JmoScalarIdentities

/-- Helper: LHS collapse for `jmoCheckR_braid_dybe`. -/
private theorem jmoCheckR_braid_lhs_eq (ε : K) (θ : K → K) (N : ℕ) (u v : K) (s : Fin N → K)
    (a b c d e f : Fin N) :
    (∑ p2 : Fin N, ∑ p3 : Fin N, ∑ q2 : Fin N,
      jmoCheckR ε θ N u (dynShift s a) (b, c) (p2, p3) *
        jmoCheckR ε θ N (u + v) s (a, p2) (d, q2) *
        jmoCheckR ε θ N v (dynShift s d) (q2, p3) (e, f)) =
      if b = c then
        jmoCheckR ε θ N u (dynShift s a) (b, b) (b, b) *
          (if d = a then jmoCheckR ε θ N (u + v) s (a, b) (a, b) *
              jmoCheckR ε θ N v (dynShift s a) (b, b) (e, f)
           else if d = b then jmoCheckR ε θ N (u + v) s (a, b) (b, a) *
              jmoCheckR ε θ N v (dynShift s b) (a, b) (e, f)
           else 0)
      else
        jmoCheckR ε θ N u (dynShift s a) (b, c) (b, c) *
          (if d = a then jmoCheckR ε θ N (u + v) s (a, b) (a, b) *
              jmoCheckR ε θ N v (dynShift s a) (b, c) (e, f)
           else if d = b then jmoCheckR ε θ N (u + v) s (a, b) (b, a) *
              jmoCheckR ε θ N v (dynShift s b) (a, c) (e, f)
           else 0) +
        jmoCheckR ε θ N u (dynShift s a) (b, c) (c, b) *
          (if d = a then jmoCheckR ε θ N (u + v) s (a, c) (a, c) *
              jmoCheckR ε θ N v (dynShift s a) (c, b) (e, f)
           else if d = c then jmoCheckR ε θ N (u + v) s (a, c) (c, a) *
              jmoCheckR ε θ N v (dynShift s c) (a, b) (e, f)
           else 0) := by
  have hfactor : ∀ p2 p3 : Fin N,
      (∑ q2 : Fin N, jmoCheckR ε θ N u (dynShift s a) (b, c) (p2, p3) *
        jmoCheckR ε θ N (u + v) s (a, p2) (d, q2) *
        jmoCheckR ε θ N v (dynShift s d) (q2, p3) (e, f)) =
      jmoCheckR ε θ N u (dynShift s a) (b, c) (p2, p3) *
        (∑ q2 : Fin N, jmoCheckR ε θ N (u + v) s (a, p2) (d, q2) *
          jmoCheckR ε θ N v (dynShift s d) (q2, p3) (e, f)) := fun p2 p3 ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q2 _ ↦ by ring
  simp_rw [hfactor]
  have hsnd : ∀ p2 p3 : Fin N,
      (∑ q2 : Fin N, jmoCheckR ε θ N (u + v) s (a, p2) (d, q2) *
        jmoCheckR ε θ N v (dynShift s d) (q2, p3) (e, f)) =
      if d = a then jmoCheckR ε θ N (u + v) s (a, p2) (a, p2) *
          jmoCheckR ε θ N v (dynShift s a) (p2, p3) (e, f)
      else if d = p2 then jmoCheckR ε θ N (u + v) s (a, p2) (p2, a) *
          jmoCheckR ε θ N v (dynShift s p2) (a, p3) (e, f)
      else 0 := fun p2 p3 ↦ by
    rw [sum_ice_snd _ (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _)]
    split_ifs with h1 h2
    · subst h1; rfl
    · subst h2; rfl
    · rfl
  simp_rw [hsnd]
  rw [sum_ice_pair _ (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _)]

/-- Helper: RHS collapse for `jmoCheckR_braid_dybe`. -/
private theorem jmoCheckR_braid_rhs_eq (ε : K) (θ : K → K) (N : ℕ) (u v : K) (s : Fin N → K)
    (a b c d e f : Fin N) :
    (∑ p1 : Fin N, ∑ p2 : Fin N, ∑ q2 : Fin N,
      jmoCheckR ε θ N v s (a, b) (p1, p2) *
        jmoCheckR ε θ N (u + v) (dynShift s p1) (p2, c) (q2, f) *
        jmoCheckR ε θ N u s (p1, q2) (d, e)) =
      if a = b then
        jmoCheckR ε θ N v s (a, a) (a, a) *
          (if f = c then jmoCheckR ε θ N (u + v) (dynShift s a) (a, c) (a, c) *
              jmoCheckR ε θ N u s (a, a) (d, e)
           else if f = a then jmoCheckR ε θ N (u + v) (dynShift s a) (a, c) (c, a) *
              jmoCheckR ε θ N u s (a, c) (d, e)
           else 0)
      else
        jmoCheckR ε θ N v s (a, b) (a, b) *
          (if f = c then jmoCheckR ε θ N (u + v) (dynShift s a) (b, c) (b, c) *
              jmoCheckR ε θ N u s (a, b) (d, e)
           else if f = b then jmoCheckR ε θ N (u + v) (dynShift s a) (b, c) (c, b) *
              jmoCheckR ε θ N u s (a, c) (d, e)
           else 0) +
        jmoCheckR ε θ N v s (a, b) (b, a) *
          (if f = c then jmoCheckR ε θ N (u + v) (dynShift s b) (a, c) (a, c) *
              jmoCheckR ε θ N u s (b, a) (d, e)
           else if f = a then jmoCheckR ε θ N (u + v) (dynShift s b) (a, c) (c, a) *
              jmoCheckR ε θ N u s (b, c) (d, e)
           else 0) := by
  have hfactor : ∀ p1 p2 : Fin N,
      (∑ q2 : Fin N, jmoCheckR ε θ N v s (a, b) (p1, p2) *
        jmoCheckR ε θ N (u + v) (dynShift s p1) (p2, c) (q2, f) *
        jmoCheckR ε θ N u s (p1, q2) (d, e)) =
      jmoCheckR ε θ N v s (a, b) (p1, p2) *
        (∑ q2 : Fin N, jmoCheckR ε θ N (u + v) (dynShift s p1) (p2, c) (q2, f) *
          jmoCheckR ε θ N u s (p1, q2) (d, e)) := fun p1 p2 ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q2 _ ↦ by ring
  simp_rw [hfactor]
  have hfst : ∀ p1 p2 : Fin N,
      (∑ q2 : Fin N, jmoCheckR ε θ N (u + v) (dynShift s p1) (p2, c) (q2, f) *
        jmoCheckR ε θ N u s (p1, q2) (d, e)) =
      if f = c then jmoCheckR ε θ N (u + v) (dynShift s p1) (p2, c) (p2, c) *
          jmoCheckR ε θ N u s (p1, p2) (d, e)
      else if f = p2 then jmoCheckR ε θ N (u + v) (dynShift s p1) (p2, c) (c, p2) *
          jmoCheckR ε θ N u s (p1, c) (d, e)
      else 0 := fun p1 p2 ↦ by
    rw [sum_ice_fst _ (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _)]
  simp_rw [hfst]
  rw [sum_ice_pair _ (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _)]

private theorem jmo_lhs_eq_rhs_of_ne_multiset {N : ℕ} {ε u v : K} {θ : K → K} {s : Fin N → K}
    {p q : Fin N × Fin N × Fin N} (hfib : tripleMultiset p ≠ tripleMultiset q) :
    (embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N (u + v) s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ))) p q =
      (embed12 (jmoCheckR ε θ N v s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N u s)) p q := by
  rw [triple_mul_eq_zero_of_ne_multiset _ _ _
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun _ _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun _ _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h) hfib,
    triple_mul_eq_zero_of_ne_multiset _ _ _
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice23 (fun _ _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h)
      (fun _ _ h ↦ multiset_eq_of_ice12 (fun _ _ ↦ jmoCheckR_apply_eq_zero _ _ _ _ _) h) hfib]

/-- Two-equal-color sector `(x, x, y)` of the JMO braid DYBE. -/
private theorem jmoCheckR_braid_dybe_two_aax {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {ε u v : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_sub : ∀ a b : Fin N, a ≠ b → θ (s a - s b - 1) ≠ 0)
    {a c d e f : Fin N} (hac : a ≠ c) :
    (embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N (u + v) s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ))) (a, a, c) (d, e, f) =
      (embed12 (jmoCheckR ε θ N v s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N u s)) (a, a, c) (d, e, f) := by
  by_cases hfib : tripleMultiset (a, a, c) = tripleMultiset (d, e, f)
  · rw [mul_23_12_23_apply, mul_12_23_12_apply, jmoCheckR_braid_lhs_eq, jmoCheckR_braid_rhs_eq]
    have hne : c ≠ a := Ne.symm hac
    have hts : dynShift s a c - dynShift s a a = s c - s a - 1 := dynShift_sub_right s hne
    have hts' : dynShift s a a - dynShift s a c = -(s c - s a - 1) := by rw [← neg_sub, hts]
    rcases tripleMultiset_eq_two hac hfib with ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩
    · rw [hd, he, hf]
      simp only [↓reduceIte, hac, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hac,
        jmoCheckR_apply_swap _ _ _ _ _ hac, jmoCheckR_apply_swap _ _ _ _ _ hne,
        hts, hts', one_mul, mul_one]
      have h := jmo_two_11 (θ := θ) hε hu hv huv (hs c a hne) (hs_sub c a hne)
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hac, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hac,
        jmoCheckR_apply_diag _ _ _ _ _ hne, jmoCheckR_apply_swap _ _ _ _ _ hac,
        hts, hts', one_mul]
      have h := jmo_two_12 (θ := θ) (ε := ε) hu hv huv (hs c a hne) (hs_sub c a hne)
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hac, hne, jmoCheckR_apply_same, jmoCheckR_apply_swap _ _ _ _ _ hac,
        hts, one_mul, mul_one]
      simp only [jmoB_def]; ring
  · exact jmo_lhs_eq_rhs_of_ne_multiset hfib

/-- Two-equal-color sector `(x, y, x)` of the JMO braid DYBE. -/
private theorem jmoCheckR_braid_dybe_two_axa {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {ε u v : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_sub : ∀ a b : Fin N, a ≠ b → θ (s a - s b - 1) ≠ 0)
    {a b d e f : Fin N} (hab : a ≠ b) :
    (embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N (u + v) s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ))) (a, b, a) (d, e, f) =
      (embed12 (jmoCheckR ε θ N v s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N u s)) (a, b, a) (d, e, f) := by
  by_cases hfib : tripleMultiset (a, a, b) = tripleMultiset (d, e, f)
  · rw [mul_23_12_23_apply, mul_12_23_12_apply, jmoCheckR_braid_lhs_eq, jmoCheckR_braid_rhs_eq]
    have hba : b ≠ a := Ne.symm hab
    have hts : dynShift s a b - dynShift s a a = s b - s a - 1 := dynShift_sub_right s hba
    have hts' : dynShift s a a - dynShift s a b = -(s b - s a - 1) := by rw [← neg_sub, hts]
    have hsba : s a - s b = -(s b - s a) := by ring
    rcases tripleMultiset_eq_two hab hfib with ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hba, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ hba,
        hts, hts', mul_one]
      have h := jmo_two_21 (θ := θ) (ε := ε) hu hv huv (hs b a hba) (hs_sub b a hba)
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hba, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ hab,
        jmoCheckR_apply_swap _ _ _ _ _ hba, hts, hts', hsba, one_mul]
      have h := jmo_two_22 (θ := θ) hε hu hv huv (hs b a hba) (hs_sub b a hba)
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hba, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ hab,
        jmoCheckR_apply_swap _ _ _ _ _ hba, hts', hsba, one_mul, mul_one, mul_zero, add_zero]
      have h := jmo_two_23 (θ := θ) (ε := ε) hu hv huv (hs b a hba) (hs_sub b a hba)
      linear_combination h
  · have hfib' : tripleMultiset (a, b, a) ≠ tripleMultiset (d, e, f) :=
      fun h ↦ hfib ((tripleMultiset_swap23 a a b).trans h)
    exact jmo_lhs_eq_rhs_of_ne_multiset hfib'

/-- Two-equal-color sector `(x, y, y)` of the JMO braid DYBE. -/
private theorem jmoCheckR_braid_dybe_two_xaa {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {ε u v : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_sub : ∀ a b : Fin N, a ≠ b → θ (s a - s b - 1) ≠ 0)
    {a b d e f : Fin N} (hab : a ≠ b) :
    (embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N (u + v) s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ))) (a, b, b) (d, e, f) =
      (embed12 (jmoCheckR ε θ N v s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N u s)) (a, b, b) (d, e, f) := by
  by_cases hfib : tripleMultiset (b, b, a) = tripleMultiset (d, e, f)
  · rw [mul_23_12_23_apply, mul_12_23_12_apply, jmoCheckR_braid_lhs_eq, jmoCheckR_braid_rhs_eq]
    have hba : b ≠ a := Ne.symm hab
    have hts : dynShift s b a - dynShift s b b = s a - s b - 1 := dynShift_sub_right s hab
    have hts' : dynShift s b b - dynShift s b a = -(s a - s b - 1) := by rw [← neg_sub, hts]
    have hsba : s b - s a = -(s a - s b) := by ring
    rcases tripleMultiset_eq_two hba hfib with ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hba, jmoCheckR_apply_same, jmoCheckR_apply_swap _ _ _ _ _ hab,
        hts', one_mul, mul_one]
      simp only [jmoB_def]; ring
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hba, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ hab, hts', hsba,
        one_mul]
      have h := jmo_two_32 (θ := θ) (ε := ε) hu hv huv (hs a b hab) (hs_sub a b hab)
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, jmoCheckR_apply_same, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_swap _ _ _ _ _ hab, jmoCheckR_apply_swap _ _ _ _ _ hba,
        hts', hsba, one_mul, mul_one]
      have h := jmo_two_33 (θ := θ) hε hu hv huv (hs a b hab) (hs_sub a b hab)
      linear_combination h
  · have hfib' : tripleMultiset (a, b, b) ≠ tripleMultiset (d, e, f) :=
      fun h ↦ hfib (((tripleMultiset_swap23 b b a).trans (tripleMultiset_swap12 b a b)).trans h)
    exact jmo_lhs_eq_rhs_of_ne_multiset hfib'

/-- Three-distinct-colors sector `(x, y, z)` of the JMO braid DYBE. -/
private theorem jmoCheckR_braid_dybe_three {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {ε u v : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    {a b c d e f : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N (u + v) s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ))) (a, b, c) (d, e, f) =
      (embed12 (jmoCheckR ε θ N v s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N u s)) (a, b, c) (d, e, f) := by
  by_cases hfib : tripleMultiset (a, b, c) = tripleMultiset (d, e, f)
  · rw [mul_23_12_23_apply, mul_12_23_12_apply, jmoCheckR_braid_lhs_eq, jmoCheckR_braid_rhs_eq]
    have hba : b ≠ a := Ne.symm hab
    have hca : c ≠ a := Ne.symm hac
    have hcb : c ≠ b := Ne.symm hbc
    have s_a_bc : dynShift s a c - dynShift s a b = s c - s b := dynShift_sub_of_ne s hca hba
    have s_a_cb : dynShift s a b - dynShift s a c = s b - s c := dynShift_sub_of_ne s hba hca
    have s_b_ac : dynShift s b c - dynShift s b a = s c - s a := dynShift_sub_of_ne s hcb hab
    have s_c_ab : dynShift s c b - dynShift s c a = s b - s a := dynShift_sub_of_ne s hbc hac
    set x1 : K := s b - s a
    set x2 : K := s c - s b
    have hx12 : s c - s a = x1 + x2 := by dsimp [x1, x2]; ring
    have hnx1 : s a - s b = -x1 := by dsimp [x1]; ring
    have hnx2 : s b - s c = -x2 := by dsimp [x2]; ring
    have hx1_ne : θ x1 ≠ 0 := hs b a hba
    have hx2_ne : θ x2 ≠ 0 := hs c b hcb
    have hx12_ne : θ (x1 + x2) ≠ 0 := by rw [← hx12]; exact hs c a hca
    rcases tripleMultiset_eq_three hab hac hbc hfib with
      ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ |
      ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩ | ⟨hd, he, hf⟩
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hbc, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hbc, jmoCheckR_apply_diag _ _ _ _ _ hac,
        jmoCheckR_apply_swap _ _ _ _ _ hab, jmoCheckR_apply_swap _ _ _ _ _ hbc,
        jmoCheckR_apply_swap _ _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ hcb,
        s_a_bc, s_a_cb, s_b_ac, hx12, hnx1, hnx2]
      have h := jmo_three_diag (θ := θ) hε hu hv huv hx1_ne hx2_ne hx12_ne
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hbc, hba, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hbc, jmoCheckR_apply_diag _ _ _ _ _ hac,
        jmoCheckR_apply_diag _ _ _ _ _ hcb, jmoCheckR_apply_swap _ _ _ _ _ hbc,
        s_a_bc, s_a_cb, hx12, hnx2, mul_zero, add_zero]
      have h := jmo_three_swap12 (θ := θ) (ε := ε) (u := v) (v := u)
        (x1 := x2) (x2 := x1) hv hu (by rw [add_comm v u]; exact huv)
        hx2_ne hx1_ne (by rw [add_comm x2 x1]; exact hx12_ne)
      rw [add_comm v u, add_comm x2 x1] at h
      linear_combination -h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hbc, hba, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_diag _ _ _ _ _ hbc, jmoCheckR_apply_diag _ _ _ _ _ hac,
        jmoCheckR_apply_diag _ _ _ _ _ hba, jmoCheckR_apply_swap _ _ _ _ _ hab,
        s_a_bc, s_b_ac, hx12, hnx1, mul_zero, add_zero]
      have h := jmo_three_swap12 (θ := θ) (ε := ε) hu hv huv hx1_ne hx2_ne hx12_ne
      linear_combination h
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hac, hbc, hba, jmoCheckR_apply_diag _ _ _ _ _ hbc,
        jmoCheckR_apply_swap _ _ _ _ _ hab, jmoCheckR_apply_swap _ _ _ _ _ hac,
        s_a_bc, s_b_ac, hx12, mul_zero, add_zero, zero_add]
      simp only [jmoB_def, jmoC_def]; ring
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hbc, hba, hca, hcb, jmoCheckR_apply_diag _ _ _ _ _ hab,
        jmoCheckR_apply_swap _ _ _ _ _ hbc, jmoCheckR_apply_swap _ _ _ _ _ hac,
        s_a_bc, s_c_ab, hx12, mul_zero, add_zero, zero_add]
      simp only [jmoB_def, jmoC_def]; ring
    · rw [hd, he, hf]
      simp only [↓reduceIte, hab, hac, hbc, hca, hcb, jmoCheckR_apply_swap _ _ _ _ _ hbc,
        jmoCheckR_apply_swap _ _ _ _ _ hac, jmoCheckR_apply_swap _ _ _ _ _ hab,
        s_a_bc, s_b_ac, s_c_ab, hx12, mul_zero, zero_add]
      simp only [jmoB_def]; ring
  · exact jmo_lhs_eq_rhs_of_ne_multiset hfib

/-- Braid-type dynamical Yang--Baxter equation for the symmetric Jimbo--Miwa--Okado braid matrix
$\check{R}^{\mathrm{JMO}}_\varepsilon$ ($\varepsilon \in \{1, -1\}$) over an arbitrary field $K$
and arbitrary `IsOddRiemannTheta θ`. -/
theorem jmoCheckR_braid_dybe {θ : K → K} [hθ : IsOddRiemannTheta θ]
    {N : ℕ} {ε u v : K} {s : Fin N → K} (hε : ε = 1 ∨ ε = -1)
    (hu : θ (u + 1) ≠ 0) (hv : θ (v + 1) ≠ 0) (huv : θ (u + v + 1) ≠ 0)
    (hs : ∀ a b : Fin N, a ≠ b → θ (s a - s b) ≠ 0)
    (hs_shift : ∀ a b : Fin N, a ≠ b → θ (s a - s b + 1) ≠ 0) :
    embed23Shifted (fun μ ↦ jmoCheckR ε θ N u (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N (u + v) s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N v (dynShift s μ)) =
      embed12 (jmoCheckR ε θ N v s) *
        embed23Shifted (fun μ ↦ jmoCheckR ε θ N (u + v) (dynShift s μ)) *
        embed12 (jmoCheckR ε θ N u s) := by
  have hs_sub : ∀ a b : Fin N, a ≠ b → θ (s a - s b - 1) ≠ 0 := fun a b hab ↦ by
    have e : s a - s b - 1 = -(s b - s a + 1) := by ring
    rw [e, hθ.neg]
    exact neg_ne_zero.mpr (hs_shift b a hab.symm)
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  by_cases hab : a = b
  · subst hab
    by_cases hac : a = c
    · subst hac
      by_cases hfib : tripleMultiset (a, a, a) = tripleMultiset (d, e, f)
      · rcases tripleMultiset_eq_same hfib with ⟨hd, he, hf⟩
        rw [hd, he, hf, mul_23_12_23_apply, mul_12_23_12_apply, jmoCheckR_braid_lhs_eq,
          jmoCheckR_braid_rhs_eq]
        simp
      · exact jmo_lhs_eq_rhs_of_ne_multiset hfib
    · exact jmoCheckR_braid_dybe_two_aax hε hu hv huv hs hs_sub hac
  · by_cases hac : a = c
    · subst hac
      exact jmoCheckR_braid_dybe_two_axa hε hu hv huv hs hs_sub hab
    · by_cases hbc : b = c
      · subst hbc
        exact jmoCheckR_braid_dybe_two_xaa hε hu hv huv hs hs_sub hab
      · exact jmoCheckR_braid_dybe_three hε hu hv huv hs hab hac hbc

end JmoModel

end EllipticDynamicalRMatrix
