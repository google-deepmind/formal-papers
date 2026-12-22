module

public import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate
public import TauCeti.LinearAlgebra.RootSystem.Affine.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice
public import TauCeti.LinearAlgebra.RootSystem.DualCoxeterNumber
public import TauCeti.LinearAlgebra.RootSystem.HighestRoot.Basic
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

/-!
# Untwisted Affine Kac–Moody Weights, Normalized Root Forms, and Diagram Symmetries

Reusable foundations under standard Lean axioms for untwisted affine Kac–Moody root and weight
spaces attached to a finite irreducible reduced crystallographic root system `P` over `ℚ` with a
chosen base `b`:

* `PaperLib.AffineKacMoody.normalizedRootForm`: the Weyl-invariant positive-definite symmetric
  bilinear form $(\cdot \mid \cdot)$ on $M$, normalized so that $(\theta \mid \theta) = 2$ for
  $\theta = b.\mathrm{highestRoot}$.
* `PaperLib.AffineKacMoody.AffineWeight`, `PaperLib.AffineKacMoody.nullRoot`,
  `PaperLib.AffineKacMoody.affineSimpleRoot`, `PaperLib.AffineKacMoody.affineForm`: affine weights
  $\lambda = (\bar{\lambda}, k, c) \in M \oplus \mathbb{Z} \oplus \mathbb{Q}$, the null root
  $\delta = (0, 0, 1)$, affine simple roots $\alpha_j$, and the standard invariant bilinear form
  $(\cdot \mid \cdot)$ on affine weights.
* `PaperLib.AffineKacMoody.fundamentalWeight`, `PaperLib.AffineKacMoody.affineComarks`,
  `PaperLib.AffineKacMoody.affineFundamentalWeight`, `PaperLib.AffineKacMoody.affineCorootPairing`,
  `PaperLib.AffineKacMoody.affineDiagramAction`: fundamental weights $\omega_i$, affine comarks
  $a_j^\vee$ summing to $h^\vee$, affine fundamental weights $\Lambda_j$, affine simple coroot
  pairings $\langle \mu, \alpha_j^\vee \rangle$, and extended Dynkin diagram automorphisms on affine
  weights.

## References

* Peter Bouwknegt, Shane Chern, Bolin Han, *q-Identities for parafermion theories*,
  arXiv:2403.03464 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Function Matrix

namespace PaperLib.AffineKacMoody

section NormalizedForm

variable {ι M N : Type*} [Fintype ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The Weyl-invariant positive-definite symmetric bilinear form $(\cdot \mid \cdot)$ on the
finite weight space $M$, normalized so that $(\theta \mid \theta) = 2$ for the highest root
$\theta = b.\mathrm{highestRoot}$. -/
def normalizedRootForm : M →ₗ[ℚ] M →ₗ[ℚ] ℚ :=
  (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) • P.RootForm

lemma normalizedRootForm_def :
    normalizedRootForm b =
      (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) • P.RootForm := by rfl

lemma normalizedRootForm_apply (x y : M) :
    normalizedRootForm b x y =
      (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) * P.RootForm x y := by rfl

/-- Symmetry of `normalizedRootForm b`. -/
theorem normalizedRootForm_symm (x y : M) :
    normalizedRootForm b x y = normalizedRootForm b y x := by
  simp only [normalizedRootForm_apply]
  congr 1
  simpa using P.rootForm_symmetric.eq x y

/-- `normalizedRootForm b` is a symmetric bilinear form. -/
theorem isSymm_normalizedRootForm : (normalizedRootForm b).IsSymm :=
  ⟨normalizedRootForm_symm b⟩

/-- Weyl-group invariance of `normalizedRootForm b`. -/
@[simp]
theorem normalizedRootForm_weylGroup_smul (w : P.weylGroup) (x y : M) :
    normalizedRootForm b (w • x) (w • y) = normalizedRootForm b x y := by
  simp only [normalizedRootForm_apply]
  congr 1
  exact RootPairing.InvariantForm.apply_weylGroup_smul P (B := P.toInvariantForm) w x y

/-- Relation between `normalizedRootForm b` and the coroot pairing:
$(\alpha_i \mid \alpha_i) \langle x, \alpha_i^\vee \rangle = 2 (x \mid \alpha_i)$. -/
theorem normalizedRootForm_self_mul_coroot' (i : ι) (x : M) :
    normalizedRootForm b (P.root i) (P.root i) * P.coroot' i x =
      2 * normalizedRootForm b x (P.root i) := by
  have h1 := congrArg (fun n : N ↦ P.toLinearMap x n) (P.rootForm_self_smul_coroot i)
  simp only [map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    P.toLinearMap_apply_apply_Polarization] at h1
  have hsym : P.RootForm (P.root i) x = P.RootForm x (P.root i) := by
    simpa using P.rootForm_symmetric.eq (P.root i) x
  change P.RootForm (P.root i) (P.root i) * P.coroot' i x = 2 * P.RootForm (P.root i) x at h1
  rw [hsym] at h1
  simp only [normalizedRootForm_apply]
  linear_combination
    (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) * h1

private lemma rootForm_highestRoot_pos [P.IsRootSystem] :
    0 < P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) :=
  P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero b.highestRoot)

private lemma rootForm_highestRoot_ne_zero [P.IsRootSystem] :
    P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) ≠ 0 :=
  (rootForm_highestRoot_pos b).ne'

/-- Normalization $(\theta \mid \theta) = 2$ on the highest root
$\theta = b.\mathrm{highestRoot}$. -/
@[simp]
theorem normalizedRootForm_highestRoot_self [P.IsRootSystem] :
    normalizedRootForm b (P.root b.highestRoot) (P.root b.highestRoot) = 2 := by
  rw [normalizedRootForm_apply, div_mul_cancel₀ _ (rootForm_highestRoot_ne_zero b)]

/-- Positive-definiteness of `normalizedRootForm b` on nonzero weights. -/
theorem normalizedRootForm_pos [P.IsRootSystem] {x : M} (hx : x ≠ 0) :
    0 < normalizedRootForm b x x := by
  rw [normalizedRootForm_apply]
  exact mul_pos (div_pos two_pos (rootForm_highestRoot_pos b))
    (P.rootForm_pos_of_ne_zero (by simp) hx)

/-- Nonnegativity of `normalizedRootForm b` on all weights. -/
theorem normalizedRootForm_nonneg [P.IsRootSystem] (x : M) :
    0 ≤ normalizedRootForm b x x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (normalizedRootForm_pos b hx).le

/-- A weight has zero self-pairing under `normalizedRootForm b` iff it is zero. -/
@[simp]
theorem normalizedRootForm_eq_zero_iff [P.IsRootSystem] {x : M} :
    normalizedRootForm b x x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (normalizedRootForm_pos b hx).ne' h

/-- Every root has strictly positive squared length under `normalizedRootForm b`. -/
theorem normalizedRootForm_root_pos [P.IsRootSystem] (i : ι) :
    0 < normalizedRootForm b (P.root i) (P.root i) :=
  normalizedRootForm_pos b (P.ne_zero i)

/-- Every root has nonzero squared length under `normalizedRootForm b`. -/
theorem normalizedRootForm_root_ne_zero [P.IsRootSystem] (i : ι) :
    normalizedRootForm b (P.root i) (P.root i) ≠ 0 :=
  (normalizedRootForm_root_pos b i).ne'

/-- Pairing with $\frac{2}{(\alpha_i \mid \alpha_i)} \alpha_i$ under `normalizedRootForm b`
equals the coroot functional $\langle \cdot, \alpha_i^\vee \rangle$. -/
theorem normalizedRootForm_right_longRootGen [P.IsRootSystem] (i : ι) (x : M) :
    normalizedRootForm b x ((2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i) =
      P.coroot' i x := by
  have h := normalizedRootForm_self_mul_coroot' b i x
  have hne := normalizedRootForm_root_ne_zero b i
  rw [map_smul, smul_eq_mul]
  calc (2 / normalizedRootForm b (P.root i) (P.root i)) * normalizedRootForm b x (P.root i)
      = (2 * normalizedRootForm b x (P.root i)) / normalizedRootForm b (P.root i) (P.root i) := by
          ring
    _ = (normalizedRootForm b (P.root i) (P.root i) * P.coroot' i x) /
          normalizedRootForm b (P.root i) (P.root i) := by rw [← h]
    _ = P.coroot' i x := mul_div_cancel_left₀ _ hne

/-- For every root $\alpha_i$, the ratio $\frac{2}{(\alpha_i \mid \alpha_i)} =
\frac{(\theta \mid \theta)}{(\alpha_i \mid \alpha_i)}$ is an integer in $\{1, 2, 3\}$. -/
theorem two_div_normalizedRootForm_root_eq_int [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (i : ι) :
    ∃ c : ℤ, (c = 1 ∨ c = 2 ∨ c = 3) ∧
      2 / normalizedRootForm b (P.root i) (P.root i) = (c : ℚ) := by
  let B := P.posRootForm ℤ
  have hlen (k : ι) : B.toInvariantForm.form (P.root k) (P.root k) = (B.rootLength k : ℚ) :=
    (B.algebraMap_rootLength k).symm
  have hli : ((B.rootLength i : ℤ) : ℚ) = P.RootForm (P.root i) (P.root i) :=
    B.algebraMap_rootLength i
  have hlθ : ((B.rootLength b.highestRoot : ℤ) : ℚ) =
      P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) :=
    B.algebraMap_rootLength b.highestRoot
  have hpos_i : 0 < B.rootLength i := B.rootLength_pos i
  have hle : B.rootLength i ≤ B.rootLength b.highestRoot :=
    b.rootLength_le_rootLength_highestRoot B i
  have hor := B.toInvariantForm.apply_eq_or i b.highestRoot
  rw [hlen i, hlen b.highestRoot] at hor
  have horZ : B.rootLength i = B.rootLength b.highestRoot ∨
      B.rootLength i = 2 * B.rootLength b.highestRoot ∨
      B.rootLength i = 3 * B.rootLength b.highestRoot ∨
      B.rootLength b.highestRoot = 2 * B.rootLength i ∨
      B.rootLength b.highestRoot = 3 * B.rootLength i := by exact_mod_cast hor
  have hcases : B.rootLength b.highestRoot = 1 * B.rootLength i ∨
      B.rootLength b.highestRoot = 2 * B.rootLength i ∨
      B.rootLength b.highestRoot = 3 * B.rootLength i := by
    rcases horZ with h | h | h | h | h <;> omega
  have hli_ne : (B.rootLength i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpos_i.ne'
  rcases hcases with h1 | h2 | h3
  · refine ⟨1, Or.inl rfl, ?_⟩
    have hq : (B.rootLength b.highestRoot : ℚ) = 1 * (B.rootLength i : ℚ) := by exact_mod_cast h1
    simp only [normalizedRootForm_apply, ← hli, ← hlθ, hq, Int.cast_one]
    field_simp [hli_ne]
  · refine ⟨2, Or.inr (Or.inl rfl), ?_⟩
    have hq : (B.rootLength b.highestRoot : ℚ) = 2 * (B.rootLength i : ℚ) := by exact_mod_cast h2
    simp only [normalizedRootForm_apply, ← hli, ← hlθ, hq, Int.cast_ofNat]
    field_simp [hli_ne]
  · refine ⟨3, Or.inr (Or.inr rfl), ?_⟩
    have hq : (B.rootLength b.highestRoot : ℚ) = 3 * (B.rootLength i : ℚ) := by exact_mod_cast h3
    simp only [normalizedRootForm_apply, ← hli, ← hlθ, hq, Int.cast_ofNat]
    field_simp [hli_ne]

private lemma polarization_scale_coroot [P.IsRootSystem] (k : ι) :
    (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) •
        P.PolarizationEquiv (P.root k) =
      (normalizedRootForm b (P.root k) (P.root k) / 2) • P.coroot k := by
  have hk_ne : P.RootForm (P.root k) (P.root k) ≠ 0 :=
    (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero k)).ne'
  have hθ_ne : P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) ≠ 0 :=
    rootForm_highestRoot_ne_zero b
  rw [P.coroot_eq_polarizationEquiv_apply_root k, smul_smul]
  congr 1; simp only [normalizedRootForm_apply]; field_simp [hk_ne, hθ_ne]

end NormalizedForm

/-! ### 2. Affine Weights, Null Root, Affine Simple Roots, and Invariant Bilinear Form -/

/-- An affine weight $\lambda = (\bar{\lambda}, k, c) \in \bar{\mathfrak{h}}^* \oplus
\mathbb{Z}\Lambda_0 \oplus \mathbb{Q}\delta$ of an untwisted affine Kac–Moody Lie algebra,
recording its finite weight part `finitePart : M`, integer level `level : ℤ`, and null-root
coordinate `nullCoord : ℚ`. -/
@[ext]
structure AffineWeight (M : Type*) where
  /-- The finite weight component $\bar{\lambda} \in \bar{\mathfrak{h}}^*$. -/
  finitePart : M
  /-- The integer level $k = \langle \lambda, K \rangle \in \mathbb{Z}$. -/
  level : ℤ
  /-- The null-root coordinate $c = \langle \lambda, d \rangle \in \mathbb{Q}$. -/
  nullCoord : ℚ

namespace AffineWeight

variable {M : Type*} [AddCommGroup M]

instance : Zero (AffineWeight M) := ⟨⟨0, 0, 0⟩⟩

instance : Add (AffineWeight M) :=
  ⟨fun μ ν ↦ ⟨μ.finitePart + ν.finitePart, μ.level + ν.level, μ.nullCoord + ν.nullCoord⟩⟩

instance : Neg (AffineWeight M) :=
  ⟨fun μ ↦ ⟨-μ.finitePart, -μ.level, -μ.nullCoord⟩⟩

instance : Sub (AffineWeight M) :=
  ⟨fun μ ν ↦ ⟨μ.finitePart - ν.finitePart, μ.level - ν.level, μ.nullCoord - ν.nullCoord⟩⟩

instance : SMul ℕ (AffineWeight M) :=
  ⟨fun n μ ↦ ⟨n • μ.finitePart, n • μ.level, n • μ.nullCoord⟩⟩

instance : SMul ℤ (AffineWeight M) :=
  ⟨fun n μ ↦ ⟨n • μ.finitePart, n • μ.level, n • μ.nullCoord⟩⟩

@[simp] lemma zero_finitePart : (0 : AffineWeight M).finitePart = 0 := rfl

@[simp] lemma zero_level : (0 : AffineWeight M).level = 0 := rfl

@[simp] lemma zero_nullCoord : (0 : AffineWeight M).nullCoord = 0 := rfl

@[simp] lemma add_finitePart (μ ν : AffineWeight M) :
    (μ + ν).finitePart = μ.finitePart + ν.finitePart := rfl

@[simp] lemma add_level (μ ν : AffineWeight M) : (μ + ν).level = μ.level + ν.level := rfl

@[simp] lemma add_nullCoord (μ ν : AffineWeight M) :
    (μ + ν).nullCoord = μ.nullCoord + ν.nullCoord := rfl

@[simp] lemma neg_finitePart (μ : AffineWeight M) : (-μ).finitePart = -μ.finitePart := rfl

@[simp] lemma neg_level (μ : AffineWeight M) : (-μ).level = -μ.level := rfl

@[simp] lemma neg_nullCoord (μ : AffineWeight M) : (-μ).nullCoord = -μ.nullCoord := rfl

@[simp] lemma sub_finitePart (μ ν : AffineWeight M) :
    (μ - ν).finitePart = μ.finitePart - ν.finitePart := rfl

@[simp] lemma sub_level (μ ν : AffineWeight M) : (μ - ν).level = μ.level - ν.level := rfl

@[simp] lemma sub_nullCoord (μ ν : AffineWeight M) :
    (μ - ν).nullCoord = μ.nullCoord - ν.nullCoord := rfl

@[simp] lemma nsmul_finitePart (n : ℕ) (μ : AffineWeight M) :
    (n • μ).finitePart = n • μ.finitePart := rfl

@[simp] lemma nsmul_level (n : ℕ) (μ : AffineWeight M) : (n • μ).level = n • μ.level := rfl

@[simp] lemma nsmul_nullCoord (n : ℕ) (μ : AffineWeight M) :
    (n • μ).nullCoord = n • μ.nullCoord := rfl

@[simp] lemma zsmul_finitePart (n : ℤ) (μ : AffineWeight M) :
    (n • μ).finitePart = n • μ.finitePart := rfl

@[simp] lemma zsmul_level (n : ℤ) (μ : AffineWeight M) : (n • μ).level = n • μ.level := rfl

@[simp] lemma zsmul_nullCoord (n : ℤ) (μ : AffineWeight M) :
    (n • μ).nullCoord = n • μ.nullCoord := rfl

instance : AddCommGroup (AffineWeight M) where
  add_assoc μ ν ξ := by ext <;> simp [add_assoc]
  zero_add μ := by ext <;> simp
  add_zero μ := by ext <;> simp
  nsmul n μ := n • μ
  nsmul_zero μ := by ext <;> simp
  nsmul_succ n μ := by ext <;> exact succ_nsmul _ n
  zsmul n μ := n • μ
  zsmul_zero' μ := by ext <;> exact zero_zsmul _
  zsmul_succ' n μ := by
    ext <;>
    · dsimp only [zsmul_finitePart, zsmul_level, zsmul_nullCoord, add_finitePart, add_level,
        add_nullCoord]
      rw [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul]
  zsmul_neg' n μ := by
    ext <;>
    · dsimp only [zsmul_finitePart, zsmul_level, zsmul_nullCoord, neg_finitePart, neg_level,
        neg_nullCoord]
      rw [natCast_zsmul]
      exact negSucc_zsmul _ n
  neg_add_cancel μ := by ext <;> simp
  sub_eq_add_neg μ ν := by ext <;> simp [sub_eq_add_neg]
  add_comm μ ν := by ext <;> simp [add_comm]

/-- Projection of `AffineWeight M` onto its finite weight component as an additive hom. -/
def finitePartHom : AffineWeight M →+ M where
  toFun := finitePart; map_zero' := rfl; map_add' _ _ := rfl

/-- Projection of `AffineWeight M` onto its level component as an additive hom. -/
def levelHom : AffineWeight M →+ ℤ where
  toFun := level; map_zero' := rfl; map_add' _ _ := rfl

/-- Projection of `AffineWeight M` onto its null-root coordinate as an additive hom. -/
def nullCoordHom : AffineWeight M →+ ℚ where
  toFun := nullCoord; map_zero' := rfl; map_add' _ _ := rfl

@[simp] lemma sum_finitePart {α : Type*} (s : Finset α) (f : α → AffineWeight M) :
    (∑ i ∈ s, f i).finitePart = ∑ i ∈ s, (f i).finitePart := map_sum finitePartHom f s

@[simp] lemma sum_level {α : Type*} (s : Finset α) (f : α → AffineWeight M) :
    (∑ i ∈ s, f i).level = ∑ i ∈ s, (f i).level := map_sum levelHom f s

@[simp] lemma sum_nullCoord {α : Type*} (s : Finset α) (f : α → AffineWeight M) :
    (∑ i ∈ s, f i).nullCoord = ∑ i ∈ s, (f i).nullCoord := map_sum nullCoordHom f s

end AffineWeight

/-- The imaginary (null) root $\delta = (0, 0, 1) \in \mathfrak{h}^*$. -/
def nullRoot {M : Type*} [Zero M] : AffineWeight M := ⟨0, 0, 1⟩

lemma nullRoot_def {M : Type*} [Zero M] : (nullRoot : AffineWeight M) = ⟨0, 0, 1⟩ := by rfl

@[simp] lemma nullRoot_finitePart {M : Type*} [Zero M] :
    (nullRoot : AffineWeight M).finitePart = 0 := by rfl

@[simp] lemma nullRoot_level {M : Type*} [Zero M] :
    (nullRoot : AffineWeight M).level = 0 := by rfl

@[simp] lemma nullRoot_nullCoord {M : Type*} [Zero M] :
    (nullRoot : AffineWeight M).nullCoord = 1 := by rfl

section AffineSimpleRoots

variable {ι M N : Type*} [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The affine simple roots $\alpha_j$ ($j \in \mathrm{Option}\; b.\mathrm{support}$), with
$\alpha_0 = \delta - \theta = (-\theta, 0, 1)$ at `none` and
$\alpha_i = (\alpha_i, 0, 0)$ at `some i`. -/
def affineSimpleRoot : Option b.support → AffineWeight M
  | none => ⟨-P.root b.highestRoot, 0, 1⟩
  | some i => ⟨P.root i, 0, 0⟩

@[simp] lemma affineSimpleRoot_none :
    affineSimpleRoot b none = ⟨-P.root b.highestRoot, 0, 1⟩ := by rfl

@[simp] lemma affineSimpleRoot_some (i : b.support) :
    affineSimpleRoot b (some i) = ⟨P.root i, 0, 0⟩ := by rfl

@[simp] lemma affineSimpleRoot_level (j : Option b.support) :
    (affineSimpleRoot b j).level = 0 := by cases j <;> rfl

/-- Null-root mark relation $\sum_{j} a_j \alpha_j = \delta$. -/
theorem sum_affineMarks_smul_affineSimpleRoot :
    ∑ j : Option b.support, b.affineMarks j • affineSimpleRoot b j = nullRoot := by
  rw [Fintype.sum_option]
  ext
  · simp [b.root_highestRoot_eq_sum_affineMarks]
  · simp
  · simp

end AffineSimpleRoots

section AffineFormSec

variable {ι M N : Type*} [Fintype ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The standard nondegenerate invariant symmetric bilinear form $(\cdot \mid \cdot)$ on affine
weights, given by $(\mu \mid \nu) = (\bar{\mu} \mid \bar{\nu}) + k_\mu c_\nu + c_\mu k_\nu$. -/
def affineForm (μ ν : AffineWeight M) : ℚ :=
  normalizedRootForm b μ.finitePart ν.finitePart +
    (μ.level : ℚ) * ν.nullCoord + μ.nullCoord * (ν.level : ℚ)

lemma affineForm_def (μ ν : AffineWeight M) :
    affineForm b μ ν =
      normalizedRootForm b μ.finitePart ν.finitePart +
        (μ.level : ℚ) * ν.nullCoord + μ.nullCoord * (ν.level : ℚ) := by rfl

/-- Symmetry of `affineForm b`. -/
theorem affineForm_symm (μ ν : AffineWeight M) :
    affineForm b μ ν = affineForm b ν μ := by
  simp only [affineForm_def, normalizedRootForm_symm b μ.finitePart ν.finitePart]; ring

@[simp] theorem affineForm_zero_left (μ : AffineWeight M) : affineForm b 0 μ = 0 := by
  simp [affineForm_def]

@[simp] theorem affineForm_zero_right (μ : AffineWeight M) : affineForm b μ 0 = 0 := by
  simp [affineForm_def]

theorem affineForm_add_left (μ₁ μ₂ ν : AffineWeight M) :
    affineForm b (μ₁ + μ₂) ν = affineForm b μ₁ ν + affineForm b μ₂ ν := by
  simp only [affineForm_def, AffineWeight.add_finitePart, AffineWeight.add_level,
    AffineWeight.add_nullCoord, map_add, LinearMap.add_apply, Int.cast_add]; ring

theorem affineForm_add_right (μ ν₁ ν₂ : AffineWeight M) :
    affineForm b μ (ν₁ + ν₂) = affineForm b μ ν₁ + affineForm b μ ν₂ := by
  rw [affineForm_symm, affineForm_add_left, affineForm_symm b ν₁ μ, affineForm_symm b ν₂ μ]

theorem affineForm_neg_left (μ ν : AffineWeight M) :
    affineForm b (-μ) ν = -affineForm b μ ν := by
  simp only [affineForm_def, AffineWeight.neg_finitePart, AffineWeight.neg_level,
    AffineWeight.neg_nullCoord, map_neg, LinearMap.neg_apply, Int.cast_neg]; ring

theorem affineForm_neg_right (μ ν : AffineWeight M) :
    affineForm b μ (-ν) = -affineForm b μ ν := by
  rw [affineForm_symm, affineForm_neg_left, affineForm_symm b ν μ]

theorem affineForm_sub_left (μ₁ μ₂ ν : AffineWeight M) :
    affineForm b (μ₁ - μ₂) ν = affineForm b μ₁ ν - affineForm b μ₂ ν := by
  rw [sub_eq_add_neg, affineForm_add_left, affineForm_neg_left, ← sub_eq_add_neg]

theorem affineForm_sub_right (μ ν₁ ν₂ : AffineWeight M) :
    affineForm b μ (ν₁ - ν₂) = affineForm b μ ν₁ - affineForm b μ ν₂ := by
  rw [sub_eq_add_neg, affineForm_add_right, affineForm_neg_right, ← sub_eq_add_neg]

theorem affineForm_zsmul_left (m : ℤ) (μ ν : AffineWeight M) :
    affineForm b (m • μ) ν = (m : ℚ) * affineForm b μ ν := by
  simp only [affineForm_def, AffineWeight.zsmul_finitePart, AffineWeight.zsmul_level,
    AffineWeight.zsmul_nullCoord, map_zsmul, LinearMap.smul_apply, Int.cast_mul, zsmul_eq_mul,
    Int.cast_id]
  ring

theorem affineForm_zsmul_right (m : ℤ) (μ ν : AffineWeight M) :
    affineForm b μ (m • ν) = (m : ℚ) * affineForm b μ ν := by
  rw [affineForm_symm, affineForm_zsmul_left, affineForm_symm b ν μ]

@[simp] theorem affineForm_nullRoot_left (μ : AffineWeight M) :
    affineForm b nullRoot μ = (μ.level : ℚ) := by simp [affineForm_def]

@[simp] theorem affineForm_nullRoot_right (μ : AffineWeight M) :
    affineForm b μ nullRoot = (μ.level : ℚ) := by simp [affineForm_def]

theorem affineForm_nullRoot_self : affineForm b nullRoot nullRoot = 0 := by simp

theorem affineForm_add_zsmul_nullRoot_self (μ : AffineWeight M) (m : ℤ) :
    affineForm b (μ + m • nullRoot) (μ + m • nullRoot) =
      affineForm b μ μ + 2 * (m : ℚ) * (μ.level : ℚ) := by
  rw [affineForm_add_left, affineForm_add_right, affineForm_add_right,
    affineForm_zsmul_left, affineForm_zsmul_right, affineForm_zsmul_left,
    affineForm_zsmul_right, affineForm_nullRoot_left, affineForm_nullRoot_right,
    affineForm_nullRoot_self]; ring

end AffineFormSec

/-! ### 3. Fundamental Weights, Comarks, and Extended Dynkin Diagram Action -/

section FundamentalWeights

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base) [P.IsRootSystem]

/-- The $i$-th fundamental weight $\omega_i \in M$ ($i \in b.\mathrm{support}$), uniquely
characterized by $\langle \omega_i, \alpha_l^\vee \rangle = \delta_{i, l}$ for
$l \in b.\mathrm{support}$. -/
def fundamentalWeight (i : b.support) : M :=
  P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i)

theorem coroot'_fundamentalWeight_self (i : b.support) :
    P.coroot' i (fundamentalWeight b i) = 1 := by
  change P.toLinearMap (P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i)) (P.coroot i) = _
  rw [← b.toCoweightBasis_apply i, LinearMap.apply_symm_toPerfPair_self,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem coroot'_fundamentalWeight_of_ne {l i : b.support} (h : i ≠ l) :
    P.coroot' l (fundamentalWeight b i) = 0 := by
  change P.toLinearMap (P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i)) (P.coroot l) = _
  rw [← b.toCoweightBasis_apply l, LinearMap.apply_symm_toPerfPair_self,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne h]

theorem coroot'_fundamentalWeight [DecidableEq ι] (l i : b.support) :
    P.coroot' l (fundamentalWeight b i) = if i = l then 1 else 0 := by
  split_ifs with h
  · subst h; exact coroot'_fundamentalWeight_self b i
  · exact coroot'_fundamentalWeight_of_ne b h

/-- Every finite weight $x \in M$ expands in the fundamental weights as
$x = \sum_{i} \langle x, \alpha_i^\vee \rangle \omega_i$. -/
theorem eq_sum_coroot'_smul_fundamentalWeight (x : M) :
    x = ∑ i : b.support, P.coroot' i x • fundamentalWeight b i := by
  apply P.toLinearMap.toPerfPair.injective
  apply b.toCoweightBasis.ext
  intro l
  rw [LinearMap.toPerfPair_apply, b.toCoweightBasis_apply]
  change P.coroot' l x =
    P.coroot' l (∑ i : b.support, P.coroot' i x • fundamentalWeight b i)
  rw [map_sum (P.coroot' l), Finset.sum_eq_single l]
  · rw [map_smul, smul_eq_mul, coroot'_fundamentalWeight_self b l, mul_one]
  · intro i _ hil
    rw [map_smul, smul_eq_mul, coroot'_fundamentalWeight_of_ne b hil, mul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

lemma coroot'_sum_fundamentalWeight (z : b.support → ℤ) (l : b.support) :
    P.coroot' l (∑ i : b.support, z i • fundamentalWeight b i) = (z l : ℚ) := by
  rw [map_sum (P.coroot' l), Finset.sum_eq_single l]
  · rw [map_zsmul, zsmul_eq_mul, coroot'_fundamentalWeight_self b l, mul_one]
  · intro i _ hil
    rw [map_zsmul, zsmul_eq_mul, coroot'_fundamentalWeight_of_ne b hil, mul_zero]
  · intro hl; exact absurd (Finset.mem_univ l) hl

end FundamentalWeights

section DiagramSymmetry

variable {ι M N : Type*} [Finite ι] [Nonempty ι]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The affine comarks $a_j^\vee$ ($j \in \mathrm{Option}\; b.\mathrm{support}$), with
$a_0^\vee = 1$ at `none` and $a_i^\vee$ the coefficient of $\alpha_i^\vee$ in
$\theta^\vee = \sum_{i} a_i^\vee \alpha_i^\vee$ at `some i`. -/
def affineComarks : Option b.support → ℤ
  | none => 1
  | some i => b.flip.toWeightBasisInt.repr (P.flip.rootSpanMem ℤ b.highestRoot) i

@[simp] lemma affineComarks_none : affineComarks b none = 1 := by rfl

/-- Expansion of the highest-root coroot $\theta^\vee = \sum_{i} a_i^\vee \alpha_i^\vee$ in simple
coroots. -/
theorem coroot_highestRoot_eq_sum_affineComarks :
    P.coroot b.highestRoot = ∑ i : b.support, affineComarks b (some i) • P.coroot i := by
  have h := congrArg Subtype.val
    (b.flip.toWeightBasisInt.sum_repr (P.flip.rootSpanMem ℤ b.highestRoot))
  rw [Submodule.coe_sum] at h
  have h2 : P.coroot b.highestRoot =
      ∑ i : b.flip.support,
        ((b.flip.toWeightBasisInt.repr (P.flip.rootSpanMem ℤ b.highestRoot)) i •
          b.flip.toWeightBasisInt i : N) := h.symm
  rw [h2]
  refine Finset.sum_bij
    (fun (i : b.flip.support) _ ↦
      (⟨i.val, Eq.mp (congrArg (i.val ∈ ·) b.flip_support) i.property⟩ : b.support))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun i _ ↦
      ⟨⟨i.val, Eq.mpr (congrArg (i.val ∈ ·) b.flip_support) i.property⟩, Finset.mem_univ _, rfl⟩)
    fun _ _ ↦ by
      rw [RootPairing.Base.coe_toWeightBasisInt_apply]
      dsimp only [affineComarks]
      congr 2

private lemma coroot'_highestRoot_eq_sum_affineComarks (x : M) :
    P.coroot' b.highestRoot x =
      ∑ i : b.support, (affineComarks b (some i) : ℚ) * P.coroot' i x := by
  change P.toLinearMap x (P.coroot b.highestRoot) =
    ∑ i : b.support, (affineComarks b (some i) : ℚ) * P.toLinearMap x (P.coroot i)
  rw [coroot_highestRoot_eq_sum_affineComarks b, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, zsmul_eq_mul, mul_comm]

/-- Every affine comark is strictly positive ($a_j^\vee \ge 1$). -/
theorem affineComarks_pos [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] [P.IsIrreducible] (j : Option b.support) : 0 < affineComarks b j := by
  let _ : Fintype ι := Fintype.ofFinite ι
  cases j with
  | none => simp
  | some i =>
    obtain ⟨f, hf_pos, hf_eq⟩ := b.exists_root_highestRoot_eq_sum_nat
    have hθ_cor :
        (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) •
          P.PolarizationEquiv (P.root b.highestRoot) = P.coroot b.highestRoot := by
      rw [polarization_scale_coroot b b.highestRoot, normalizedRootForm_highestRoot_self b,
        div_self two_ne_zero, one_smul]
    have hpol :
        P.PolarizationEquiv (P.root b.highestRoot) =
          ∑ k ∈ b.support, f k • P.PolarizationEquiv (P.root k) := by
      rw [hf_eq, P.polarizationEquiv_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_nsmul, ← P.polarizationEquiv_apply]
    have h_expand_q :
        P.coroot b.highestRoot =
          ∑ l : b.support,
            ((f l : ℚ) * (normalizedRootForm b (P.root l) (P.root l) / 2)) • P.coroot l := by
      rw [← hθ_cor, hpol, Finset.smul_sum,
        ← Finset.sum_coe_sort b.support
          (fun l ↦ (2 / P.RootForm (P.root b.highestRoot) (P.root b.highestRoot)) •
            (f l • P.PolarizationEquiv (P.root l)))]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [smul_comm, polarization_scale_coroot b l, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    have h_com_q :
        P.coroot b.highestRoot =
          ∑ l : b.support, (affineComarks b (some l) : ℚ) • P.coroot l := by
      rw [coroot_highestRoot_eq_sum_affineComarks b]
      exact Finset.sum_congr rfl fun l _ ↦ (Int.cast_smul_eq_zsmul ℚ _ _).symm
    have hlin : LinearIndependent ℚ (fun l : b.support ↦ P.coroot (l : ι)) :=
      b.linearIndepOn_coroot
    have hdiff :
        ∑ l : b.support,
          ((affineComarks b (some l) : ℚ) -
            (f l : ℚ) * (normalizedRootForm b (P.root l) (P.root l) / 2)) •
            P.coroot (l : ι) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← h_com_q, ← h_expand_q, sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hlin _ hdiff i
    rw [sub_eq_zero] at hcoeff
    have hpos_q : (0 : ℚ) < (affineComarks b (some i) : ℚ) := by
      rw [hcoeff]
      exact mul_pos (Nat.cast_pos.mpr (hf_pos i i.property))
        (div_pos (normalizedRootForm_root_pos b i) two_pos)
    exact Int.cast_pos.mp hpos_q

/-- The sum of the affine comarks equals the dual Coxeter number
$h^\vee = b.\mathrm{dualCoxeterNumber}$. -/
theorem sum_affineComarks :
    ∑ j : Option b.support, affineComarks b j = b.dualCoxeterNumber := by
  classical
  rw [Fintype.sum_option, affineComarks_none, b.dualCoxeterNumber_def, add_comm]
  congr 1
  have h := b.flip.height_eq_sum (i := b.highestRoot)
    (f := fun k ↦ if hk : k ∈ b.support then affineComarks b (some ⟨k, hk⟩) else 0) ?_
  · rw [h, b.flip_support, ← Finset.sum_coe_sort b.support]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.property]
  · change P.coroot b.highestRoot =
      ∑ j ∈ b.flip.support, (if hk : j ∈ b.support then affineComarks b (some ⟨j, hk⟩) else 0) •
        P.coroot j
    rw [b.flip_support, coroot_highestRoot_eq_sum_affineComarks b, ← Finset.sum_coe_sort b.support]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [i.property]

/-- The affine comarks form a right null vector of `b.affineCartanMatrix`. -/
theorem affineCartanMatrix_mulVec_affineComarks [P.IsCrystallographic] :
    b.affineCartanMatrix *ᵥ affineComarks b = 0 := by
  have hpair (k : ι) :
      P.pairingIn ℤ k b.highestRoot =
        ∑ i : b.support, P.pairingIn ℤ k i * affineComarks b (some i) := by
    apply FaithfulSMul.algebraMap_injective ℤ ℚ
    simp only [RootPairing.algebraMap_pairingIn, map_sum, map_mul, ← P.root_coroot'_eq_pairing]
    rw [coroot'_highestRoot_eq_sum_affineComarks b (P.root k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [P.root_coroot'_eq_pairing]
    simp only [eq_intCast, mul_comm]
  ext j
  rcases j with _ | l <;>
    simp only [mulVec, dotProduct, Fintype.sum_option, affineComarks_none, mul_one,
      RootPairing.Base.affineCartanMatrix_apply_same,
      RootPairing.Base.affineCartanMatrix_none_some,
      RootPairing.Base.affineCartanMatrix_some_none,
      RootPairing.Base.affineCartanMatrix_some_some,
      neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, ← hpair, P.pairingIn_same]
  · norm_num
  · simp

/-- Any symmetry $\sigma \in \mathrm{TauCeti.matrixSymmetryGroup}\; b.\mathrm{affineCartanMatrix}$
preserves the affine comarks. -/
theorem affineComarks_apply_of_mem_matrixSymmetryGroup [P.IsRootSystem]
    [P.IsCrystallographic] {σ : Equiv.Perm (Option b.support)}
    (hσ : σ ∈ TauCeti.matrixSymmetryGroup b.affineCartanMatrix)
    (j : Option b.support) :
    affineComarks b (σ j) = affineComarks b j := by
  have hker : ∀ v : Option b.support → ℤ,
      b.affineCartanMatrix *ᵥ v = 0 → v = v none • affineComarks b := by
    intro v hv
    set w := v - v none • affineComarks b with hw
    have hw0 : w none = 0 := by simp [hw]
    have hwA : b.affineCartanMatrix *ᵥ w = 0 := by
      rw [hw, mulVec_sub, mulVec_smul, affineCartanMatrix_mulVec_affineComarks b,
        hv, smul_zero, sub_zero]
    have hfin : b.cartanMatrix *ᵥ (w ∘ some) = 0 := by
      ext i
      have := congrFun hwA (some i)
      simpa [mulVec, dotProduct, Fintype.sum_option, hw0,
        RootPairing.Base.cartanMatrixIn_def] using this
    have hsome := b.cartanMatrix_nondegenerate.separatingRight.eq_zero_of_mulVec_eq_zero hfin
    rw [← sub_eq_zero]
    ext k
    rcases k with _ | i
    · exact hw0
    · exact congrFun hsome i
  have hnull : b.affineCartanMatrix *ᵥ (affineComarks b ∘ σ) = 0 := by
    ext r
    have hr := congrFun (affineCartanMatrix_mulVec_affineComarks b) (σ r)
    simp only [mulVec, dotProduct, Pi.zero_apply] at hr ⊢
    rw [← hr]
    conv_rhs => rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun c _ ↦ by
      have hentry := congrFun₂ (TauCeti.mem_matrixSymmetryGroup_iff.mp hσ) r c
      simp only [Matrix.submatrix_apply, Function.comp_apply] at hentry ⊢
      rw [hentry]
  have hc (k : Option b.support) :
      affineComarks b (σ k) = affineComarks b (σ none) * affineComarks b k :=
    congrFun (hker (affineComarks b ∘ σ) hnull) k
  have hsum : affineComarks b (σ none) * ∑ k, affineComarks b k =
      1 * ∑ k, affineComarks b k := by
    rw [one_mul, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun k _ ↦ (hc k).symm
  have hpos : (0 : ℤ) < ∑ k, affineComarks b k := by
    let _ : Fintype ι := Fintype.ofFinite ι
    let v : M := ∑ i : b.support, fundamentalWeight b i
    have hv_cor (l : b.support) : P.coroot' l v = 1 := by
      have h1 := coroot'_sum_fundamentalWeight b (fun _ ↦ 1) l
      simpa [v] using h1
    have hv_form (l : b.support) : 0 < normalizedRootForm b v (P.root l) := by
      have h1 := normalizedRootForm_self_mul_coroot' b l v
      rw [hv_cor l, mul_one] at h1
      linarith [normalizedRootForm_root_pos b l]
    obtain ⟨g, hg_supp, hg_sign, hg_eq⟩ := b.exists_root_eq_sum_int b.highestRoot
    have hg_nonneg : ∀ j ∈ b.support, 0 ≤ g j := by
      rcases hg_sign with hpos_g | hneg_g
      · intro j _; exact hpos_g.le j
      · exfalso
        have hht : b.height b.highestRoot ≤ 0 := by
          rw [b.height_eq_sum hg_eq]; exact Finset.sum_nonpos fun j _ ↦ hneg_g.le j
        exact (b.isPos_highestRoot).not_ge hht
    have hθ_form : 0 < normalizedRootForm b v (P.root b.highestRoot) := by
      rw [hg_eq, map_sum]
      refine Finset.sum_pos' (fun j hj ↦ ?_) ?_
      · rw [map_zsmul, zsmul_eq_mul]
        exact mul_nonneg (by exact_mod_cast hg_nonneg j hj) (hv_form ⟨j, hj⟩).le
      · rcases hg_sign with hpos_g | hneg_g
        · obtain ⟨j₀, hj₀⟩ := (Pi.lt_def.mp hpos_g).2
          have hj₀_supp : j₀ ∈ b.support := hg_supp (Function.mem_support.mpr hj₀.ne')
          refine ⟨j₀, hj₀_supp, ?_⟩
          rw [map_zsmul, zsmul_eq_mul]
          exact mul_pos (Int.cast_pos.mpr hj₀) (hv_form ⟨j₀, hj₀_supp⟩)
        · exfalso
          have hht : b.height b.highestRoot ≤ 0 := by
            rw [b.height_eq_sum hg_eq]; exact Finset.sum_nonpos fun j _ ↦ hneg_g.le j
          exact (b.isPos_highestRoot).not_ge hht
    have hθ_cor : 0 < P.coroot' b.highestRoot v := by
      have h1 := normalizedRootForm_self_mul_coroot' b b.highestRoot v
      have h2 : 0 < normalizedRootForm b (P.root b.highestRoot) (P.root b.highestRoot) *
          P.coroot' b.highestRoot v := by linarith
      exact pos_of_mul_pos_right h2 (normalizedRootForm_root_pos b b.highestRoot).le
    have hsum_q : (0 : ℚ) < ∑ i : b.support, (affineComarks b (some i) : ℚ) := by
      rw [coroot'_highestRoot_eq_sum_affineComarks b v] at hθ_cor
      simpa [hv_cor] using hθ_cor
    have hsum_z : (0 : ℤ) < ∑ i : b.support, affineComarks b (some i) := by
      exact_mod_cast hsum_q
    rw [Fintype.sum_option, affineComarks_none]
    omega
  rw [hc, mul_right_cancel₀ hpos.ne' hsum, one_mul]

theorem coroot'_highestRoot_fundamentalWeight [P.IsRootSystem] (i : b.support) :
    P.coroot' b.highestRoot (fundamentalWeight b i) = (affineComarks b (some i) : ℚ) := by
  rw [coroot'_highestRoot_eq_sum_affineComarks b, Finset.sum_eq_single i]
  · rw [coroot'_fundamentalWeight_self b i, mul_one]
  · intro l _ hli
    rw [coroot'_fundamentalWeight_of_ne b hli.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The affine fundamental weights $\Lambda_j$ ($j \in \mathrm{Option}\; b.\mathrm{support}$), with
$\Lambda_0 = (0, 1, 0)$ at `none` and $\Lambda_i = (\omega_i, a_i^\vee, 0)$ at `some i`. -/
def affineFundamentalWeight [P.IsRootSystem] : Option b.support → AffineWeight M
  | none => ⟨0, 1, 0⟩
  | some i => ⟨fundamentalWeight b i, affineComarks b (some i), 0⟩

/-- The pairing $\langle \mu, \alpha_j^\vee \rangle$ of an affine weight $\mu$ with the $j$-th
affine simple coroot ($j \in \mathrm{Option}\; b.\mathrm{support}$). -/
def affineCorootPairing : Option b.support → AffineWeight M → ℚ
  | none, μ => (μ.level : ℚ) - P.coroot' b.highestRoot μ.finitePart
  | some i, μ => P.coroot' i μ.finitePart

@[simp] lemma affineCorootPairing_none (μ : AffineWeight M) :
    affineCorootPairing b none μ = (μ.level : ℚ) - P.coroot' b.highestRoot μ.finitePart := by rfl

@[simp] lemma affineCorootPairing_some (i : b.support) (μ : AffineWeight M) :
    affineCorootPairing b (some i) μ = P.coroot' i μ.finitePart := by rfl

theorem affineCorootPairing_add (j : Option b.support) (μ ν : AffineWeight M) :
    affineCorootPairing b j (μ + ν) = affineCorootPairing b j μ + affineCorootPairing b j ν := by
  cases j with
  | none =>
    simp only [affineCorootPairing_none, AffineWeight.add_level, AffineWeight.add_finitePart,
      Int.cast_add, map_add]; ring
  | some i => simp [affineCorootPairing_some]

@[simp] theorem affineCorootPairing_nullRoot (j : Option b.support) :
    affineCorootPairing b j nullRoot = 0 := by cases j <;> simp

@[simp]
theorem affineCorootPairing_affineFundamentalWeight_self [P.IsRootSystem]
    (j : Option b.support) :
    affineCorootPairing b j (affineFundamentalWeight b j) = 1 := by
  cases j with
  | none => simp [affineFundamentalWeight]
  | some i =>
    rw [affineCorootPairing_some, affineFundamentalWeight, coroot'_fundamentalWeight_self b i]

@[simp]
theorem affineCorootPairing_affineFundamentalWeight_of_ne [P.IsRootSystem]
    {j l : Option b.support} (h : j ≠ l) :
    affineCorootPairing b j (affineFundamentalWeight b l) = 0 := by
  cases j with
  | none =>
    cases l with
    | none => exact absurd rfl h
    | some i => simp [affineFundamentalWeight, coroot'_highestRoot_fundamentalWeight b i]
  | some i =>
    cases l with
    | none => simp [affineFundamentalWeight]
    | some i' =>
      have hii' : i' ≠ i := fun heq ↦ h (congrArg some heq.symm)
      simp [affineFundamentalWeight, coroot'_fundamentalWeight_of_ne b hii']

theorem affineCorootPairing_affineFundamentalWeight [DecidableEq ι] [P.IsRootSystem]
    (j l : Option b.support) :
    affineCorootPairing b j (affineFundamentalWeight b l) = if j = l then 1 else 0 := by
  split_ifs with h
  · subst h; exact affineCorootPairing_affineFundamentalWeight_self b j
  · exact affineCorootPairing_affineFundamentalWeight_of_ne b h

/-- The sum $\sum_{j} a_j^\vee \langle \mu, \alpha_j^\vee \rangle$ equals $\mu.\mathrm{level}$. -/
theorem sum_affineComarks_mul_affineCorootPairing (μ : AffineWeight M) :
    ∑ j : Option b.support, (affineComarks b j : ℚ) * affineCorootPairing b j μ =
      (μ.level : ℚ) := by
  rw [Fintype.sum_option]
  simp only [affineComarks_none, Int.cast_one, one_mul, affineCorootPairing_none,
    affineCorootPairing_some, coroot'_highestRoot_eq_sum_affineComarks b μ.finitePart]
  ring

/-- The induced action of a permutation $\sigma$ of the extended Dynkin diagram on affine weights,
permuting the affine Dynkin labels by $(\sigma \cdot \mu)_j = \mu_{\sigma^{-1} j}$ while
preserving the level and null-root coordinate. -/
def affineDiagramAction [P.IsRootSystem] (σ : Equiv.Perm (Option b.support))
    (μ : AffineWeight M) : AffineWeight M where
  finitePart :=
    ∑ i : b.support, affineCorootPairing b (σ⁻¹ (some i)) μ • fundamentalWeight b i
  level := μ.level
  nullCoord := μ.nullCoord

@[simp] lemma affineDiagramAction_level [P.IsRootSystem]
    (σ : Equiv.Perm (Option b.support)) (μ : AffineWeight M) :
    (affineDiagramAction b σ μ).level = μ.level := by rfl

@[simp] lemma affineDiagramAction_nullCoord [P.IsRootSystem]
    (σ : Equiv.Perm (Option b.support)) (μ : AffineWeight M) :
    (affineDiagramAction b σ μ).nullCoord = μ.nullCoord := by rfl

/-- For $\sigma \in \mathrm{TauCeti.matrixSymmetryGroup}\; b.\mathrm{affineCartanMatrix}$,
`affineDiagramAction b σ` permutes the affine Dynkin labels via $\sigma^{-1}$. -/
theorem affineCorootPairing_affineDiagramAction [P.IsRootSystem]
    [P.IsCrystallographic] {σ : Equiv.Perm (Option b.support)}
    (hσ : σ ∈ TauCeti.matrixSymmetryGroup b.affineCartanMatrix)
    (j : Option b.support) (μ : AffineWeight M) :
    affineCorootPairing b j (affineDiagramAction b σ μ) =
      affineCorootPairing b (σ⁻¹ j) μ := by
  cases j with
  | some i =>
    rw [affineCorootPairing_some]
    dsimp only [affineDiagramAction]
    rw [map_sum (P.coroot' i), Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul, coroot'_fundamentalWeight_self b i, mul_one]
    · intro l _ hli
      rw [map_smul, smul_eq_mul, coroot'_fundamentalWeight_of_ne b hli, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  | none =>
    simp only [affineCorootPairing_none, affineDiagramAction]
    have hpair :
        P.coroot' b.highestRoot
            (∑ i : b.support, affineCorootPairing b (σ⁻¹ (some i)) μ • fundamentalWeight b i) =
          ∑ i : b.support,
            (affineComarks b (some i) : ℚ) * affineCorootPairing b (σ⁻¹ (some i)) μ := by
      rw [coroot'_highestRoot_eq_sum_affineComarks b]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_sum (P.coroot' l), Finset.sum_eq_single l]
      · rw [map_smul, smul_eq_mul, coroot'_fundamentalWeight_self b l, mul_one, mul_comm]
      · intro i _ hil
        rw [map_smul, smul_eq_mul, coroot'_fundamentalWeight_of_ne b hil, mul_zero]
      · intro hl; exact absurd (Finset.mem_univ l) hl
    rw [hpair]
    have hsum := sum_affineComarks_mul_affineCorootPairing b μ
    have hreindex :
        ∑ r : Option b.support, (affineComarks b r : ℚ) * affineCorootPairing b r μ =
          ∑ r : Option b.support,
            (affineComarks b (σ⁻¹ r) : ℚ) * affineCorootPairing b (σ⁻¹ r) μ :=
      (Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl).symm
    rw [hreindex, Fintype.sum_option] at hsum
    have hinv_mem : σ⁻¹ ∈ TauCeti.matrixSymmetryGroup b.affineCartanMatrix := inv_mem hσ
    have hcom_none := affineComarks_apply_of_mem_matrixSymmetryGroup b hinv_mem none
    have hcom_some (i : b.support) :=
      affineComarks_apply_of_mem_matrixSymmetryGroup b hinv_mem (some i)
    simp only [hcom_none, affineComarks_none, Int.cast_one, one_mul] at hsum
    have hsum' :
        affineCorootPairing b (σ⁻¹ none) μ +
          ∑ i : b.support,
            (affineComarks b (some i) : ℚ) * affineCorootPairing b (σ⁻¹ (some i)) μ =
          (μ.level : ℚ) := by
      convert hsum using 2
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcom_some i]
    linarith

@[simp]
theorem affineDiagramAction_one [P.IsRootSystem] (μ : AffineWeight M) :
    affineDiagramAction b 1 μ = μ := by
  ext
  · dsimp only [affineDiagramAction]
    simpa using (eq_sum_coroot'_smul_fundamentalWeight b μ.finitePart).symm
  · rfl
  · rfl

theorem affineDiagramAction_mul [P.IsRootSystem] [P.IsCrystallographic]
    {σ₁ σ₂ : Equiv.Perm (Option b.support)}
    (hσ₂ : σ₂ ∈ TauCeti.matrixSymmetryGroup b.affineCartanMatrix)
    (μ : AffineWeight M) :
    affineDiagramAction b (σ₁ * σ₂) μ =
      affineDiagramAction b σ₁ (affineDiagramAction b σ₂ μ) := by
  ext
  · simp only [affineDiagramAction, _root_.mul_inv_rev, Equiv.Perm.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change affineCorootPairing b (σ₂⁻¹ (σ₁⁻¹ (some i))) μ • fundamentalWeight b i =
      affineCorootPairing b (σ₁⁻¹ (some i)) (affineDiagramAction b σ₂ μ) • fundamentalWeight b i
    rw [affineCorootPairing_affineDiagramAction b hσ₂]
  · rfl
  · rfl

end DiagramSymmetry

end PaperLib.AffineKacMoody
