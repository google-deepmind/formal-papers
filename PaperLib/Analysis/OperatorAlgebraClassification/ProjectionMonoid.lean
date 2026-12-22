module

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison

/-!
# Stabilized Matrix Projections and the Projection Monoid $\mathcal{V}(A)$
Given a (possibly non-unital) $*$-semiring $A$, identifying dimension-indexed matrix projections
$(n, p)$ ($p \in \mathcal{P}(\mathrm{M}_n(A))$) via rectangular partial-isometry witnesses
($V^* V = p$, $V V^* = q$) produces the stabilized projection monoid $\mathcal{V}(A)$
(`StarProjection.ProjectionMonoid A`), the additive abelian monoid underlying operator $K_0$-theory.

## Main declarations
- `StarProjection.MatrixProjection`, `StarProjection.MatrixProjection.zero`,
  `StarProjection.MatrixProjection.blockSum`, `StarProjection.MatrixProjection.pad`,
  `StarProjection.MatrixProjection.padTo`, `StarProjection.MatrixProjection.ofLevelOne`,
  `StarProjection.MatrixProjection.unit`: matrix $*$-projections, block sums, and zero-padding.
- `StarProjection.StablyEquiv`, `StarProjection.matrixProjectionSetoid`,
  `StarProjection.stablyEquiv_iff_exists_murrayVonNeumannEquiv_padTo`,
  `StarProjection.stablyEquiv_iff_forall_murrayVonNeumannEquiv_padTo`: stabilized Murray–von
  Neumann equivalence and padded square-matrix characterizations.
- `StarProjection.ProjectionMonoid`, `StarProjection.ProjectionMonoid.instAddCommMonoid`,
  `StarProjection.ProjectionMonoid.ofProj_add_of_mul_eq_zero`,
  `StarProjection.ProjectionMonoid.scale`, `StarProjection.ProjectionMonoid.unitClass`,
  `StarProjection.ProjectionMonoid.ofProj_one`: abelian monoid $\mathcal{V}(A)$, orthogonal
  internal addition, scale $\Sigma_{\mathcal{V}}(A)$, and $[n, I_n] = n \cdot u_{\mathcal{V}}(A)$.
- `StarProjection.ProjectionMonoid.map`, `StarProjection.ProjectionMonoid.congr`,
  `StarProjection.ProjectionMonoid.congrStarAlgEquiv`,
  `StarProjection.ProjectionMonoid.map_conjStarAlgAut`,
  `StarProjection.ProjectionMonoid.prodAddEquiv`: functoriality, inner unitary triviality, and
  $\mathcal{V}(A \times B) \simeq_+ \mathcal{V}(A) \times \mathcal{V}(B)$.
- `StarProjection.StablyEquiv.trace_eq`, `StarProjection.ProjectionMonoid.traceHom`,
  `StarProjection.ProjectionMonoid.unitClass_complex_ne_zero`,
  `Int.eq_zero_of_isStarProjection_matrix_evenStarSubalgebra`,
  `Int.instSubsingletonProjectionMonoidEvenStarSubalgebra`: trace invariant and `[Nontrivial]`
  separation/degeneration witnesses ($\mathbb{C}$ vs $2\mathbb{Z}$).
-/

@[expose] public section

open scoped Matrix

namespace StarProjection

/-! ### Dimension-Indexed Matrix Projections -/

/-- A dimension-indexed matrix $*$-projection $(n, p)$ over $A$, consisting of a matrix size
$n \in \mathbb{N}$ and a self-adjoint idempotent matrix $p \in \mathcal{P}(\mathrm{M}_n(A))$. -/
def MatrixProjection (A : Type*) [Mul A] [AddCommMonoid A] [Star A] : Type _ :=
  {P : Σ n : ℕ, Matrix (Fin n) (Fin n) A // IsStarProjection P.2}

namespace MatrixProjection

section Basic
variable {A : Type*} [Mul A] [AddCommMonoid A] [Star A]
/-- Matrix dimension $n \in \mathbb{N}$ of a matrix projection $P = (n, p)$. -/
def size (P : MatrixProjection A) : ℕ := P.val.1

/-- Definitional equation for `MatrixProjection.size`. -/
lemma size_def (P : MatrixProjection A) : P.size = P.val.1 := rfl

/-- Underlying square $*$-projection matrix $p \in \mathrm{M}_n(A)$ of $P = (n, p)$. -/
def proj (P : MatrixProjection A) : Matrix (Fin P.size) (Fin P.size) A := P.val.2

/-- Definitional equation for `MatrixProjection.proj`. -/
lemma proj_def (P : MatrixProjection A) : P.proj = P.val.2 := rfl

/-- The underlying square matrix `P.proj` of $P$ is a $*$-projection. -/
lemma isStarProjection (P : MatrixProjection A) : IsStarProjection P.proj := P.property

/-- The underlying matrix of a `MatrixProjection` is conjugate-transpose invariant. -/
@[simp] lemma conjTranspose_proj (P : MatrixProjection A) : P.projᴴ = P.proj :=
  P.isStarProjection.isSelfAdjoint.star_eq

/-- The underlying matrix of a `MatrixProjection` is idempotent. -/
@[simp] lemma proj_mul_proj (P : MatrixProjection A) : P.proj * P.proj = P.proj :=
  P.isStarProjection.isIdempotentElem.eq

/-- Construct a `MatrixProjection A` from $p \in \mathrm{M}_n(A)$ and `hp : IsStarProjection p`. -/
def mk {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) : MatrixProjection A :=
  ⟨⟨n, p⟩, hp⟩

/-- Definitional equation for `MatrixProjection.mk`. -/
lemma mk_def {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    mk p hp = ⟨⟨n, p⟩, hp⟩ := rfl

/-- The dimension of `mk p hp` is $n$. -/
@[simp, grind =] lemma size_mk {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp) : (mk p hp).size = n :=
  rfl

/-- The underlying matrix of `mk p hp` is $p$. -/
@[simp, grind =] lemma proj_mk {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp) : (mk p hp).proj = p :=
  rfl

/-- Eta-reduction reconstructing a `MatrixProjection` from its matrix and projection proof. -/
@[simp] lemma mk_proj (P : MatrixProjection A) : mk P.proj P.isStarProjection = P := rfl

/-- Equality of matrix projections from matching dimensions and `Fin.cast`-aligned entries. -/
lemma eq_of_size_eq {P Q : MatrixProjection A} (hsize : P.size = Q.size)
    (hproj : ∀ i j : Fin P.size, P.proj i j = Q.proj (i.cast hsize) (j.cast hsize)) : P = Q := by
  rcases P with ⟨⟨m, p⟩, hp⟩; rcases Q with ⟨⟨n, q⟩, hq⟩
  dsimp [size, proj] at hsize hproj; subst hsize
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Matrix.ext hproj)))

/-- Extensionality characterization for `MatrixProjection A`. -/
lemma ext_iff {P Q : MatrixProjection A} :
    P = Q ↔ ∃ hsize : P.size = Q.size,
      ∀ i j : Fin P.size, P.proj i j = Q.proj (i.cast hsize) (j.cast hsize) :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hsize, hproj⟩ ↦ eq_of_size_eq hsize hproj⟩

/-- Two same-size matrix projections are equal iff their underlying matrices are equal. -/
@[simp] lemma mk_eq_mk_iff {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    {hp : IsStarProjection p} {hq : IsStarProjection q} : mk p hp = mk q hq ↔ p = q :=
  ⟨fun h ↦ Matrix.ext fun i j ↦ (ext_iff.mp h).2 i j, fun h ↦ by subst h; rfl⟩

/-- Reindexing a square $*$-projection matrix along an equivalence preserves `IsStarProjection`. -/
lemma isStarProjection_reindex {m n : ℕ} (e : Fin m ≃ Fin n) {p : Matrix (Fin m) (Fin m) A}
    (hp : IsStarProjection p) : IsStarProjection (Matrix.reindex e e p) :=
  ⟨by rw [IsIdempotentElem, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
      hp.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_reindex,
        ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]⟩

/-- Reindex a matrix projection along an equality `P.size = N` of dimensions. -/
def castSize (P : MatrixProjection A) {N : ℕ} (h : P.size = N) : MatrixProjection A :=
  mk (Matrix.reindex (finCongr h) (finCongr h) P.proj)
    (isStarProjection_reindex (finCongr h) P.isStarProjection)

/-- Definitional equation for `MatrixProjection.castSize`. -/
lemma castSize_def (P : MatrixProjection A) {N : ℕ} (h : P.size = N) :
    P.castSize h = mk (Matrix.reindex (finCongr h) (finCongr h) P.proj)
      (isStarProjection_reindex (finCongr h) P.isStarProjection) := rfl

/-- The dimension of `P.castSize h` is the target size $N$. -/
@[simp, grind =] lemma size_castSize (P : MatrixProjection A) {N} (h : P.size = N) :
    (P.castSize h).size = N := rfl

/-- Entrywise formula for the matrix of `P.castSize h`. -/
@[simp, grind =] lemma proj_castSize_apply (P : MatrixProjection A) {N : ℕ} (h : P.size = N)
    (i j : Fin N) : (P.castSize h).proj i j = P.proj (i.cast h.symm) (j.cast h.symm) := rfl

/-- Dimension casting along `rfl` is the identity on `MatrixProjection A`. -/
@[simp] lemma castSize_rfl (P : MatrixProjection A) : P.castSize rfl = P :=
  eq_of_size_eq rfl fun _ _ ↦ rfl

/-- The $1 \times 1$ matrix formed from $p \in \mathcal{P}(A)$ is a $*$-projection. -/
lemma isStarProjection_finOne {p : A} (hp : IsStarProjection p) :
    IsStarProjection (Matrix.of fun _ _ : Fin 1 ↦ p) :=
  ⟨Matrix.ext fun i j ↦ by
     rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one]
     exact hp.isIdempotentElem.eq,
   Matrix.ext fun _ _ ↦ hp.isSelfAdjoint.star_eq⟩

/-- Embed $p \in \mathcal{P}(A)$ as the $1 \times 1$ matrix projection $(1, \mathrm{diag}(p))$. -/
def ofLevelOne (p : A) (hp : IsStarProjection p) : MatrixProjection A :=
  mk (Matrix.of fun _ _ : Fin 1 ↦ p) (isStarProjection_finOne hp)

/-- Definitional equation for `MatrixProjection.ofLevelOne`. -/
lemma ofLevelOne_def (p : A) (hp : IsStarProjection p) :
    ofLevelOne p hp = mk (Matrix.of fun _ _ : Fin 1 ↦ p) (isStarProjection_finOne hp) := rfl

/-- The dimension of `ofLevelOne p hp` is $1$. -/
@[simp, grind =] lemma size_ofLevelOne (p : A) (hp) : (ofLevelOne p hp).size = 1 := rfl

/-- The underlying matrix of `ofLevelOne p hp` is the $1 \times 1$ matrix with entry $p$. -/
@[simp, grind =] lemma proj_ofLevelOne (p : A) (hp) :
    (ofLevelOne p hp).proj = Matrix.of fun _ _ : Fin 1 ↦ p := rfl

end Basic

section NonUnitalNonAssocSemiring
variable {A B : Type*} [NonUnitalNonAssocSemiring A] [StarRing A]
  [NonUnitalNonAssocSemiring B] [StarRing B]

/-- The level-$0$ zero matrix projection $(0, 0_0)$. -/
def zero : MatrixProjection A := mk (0 : Matrix (Fin 0) (Fin 0) A) (.zero _)

/-- Definitional equation for `MatrixProjection.zero`. -/
lemma zero_def : (zero : MatrixProjection A) = mk (0 : Matrix (Fin 0) (Fin 0) A) (.zero _) := rfl

/-- Zero instance on `MatrixProjection A`, given by `zero`. -/
instance instZero : Zero (MatrixProjection A) := ⟨zero⟩

/-- The dimension of `MatrixProjection.zero` is $0$. -/
@[simp, grind =] lemma size_zero : (zero : MatrixProjection A).size = 0 := rfl

/-- The underlying matrix of `MatrixProjection.zero` is $0$. -/
@[simp, grind =] lemma proj_zero : (zero : MatrixProjection A).proj = 0 := rfl

/-- The `0` notation on `MatrixProjection A` coincides with `MatrixProjection.zero`. -/
@[simp] lemma zero_eq_zero : (0 : MatrixProjection A) = zero := rfl

/-- The $n \times n$ zero matrix projection $(n, 0_n)$. -/
def zeroOfSize (n : ℕ) : MatrixProjection A := mk (0 : Matrix (Fin n) (Fin n) A) (.zero _)

/-- Definitional equation for `MatrixProjection.zeroOfSize`. -/
lemma zeroOfSize_def (n : ℕ) :
    (zeroOfSize n : MatrixProjection A) = mk (0 : Matrix (Fin n) (Fin n) A) (.zero _) := rfl

/-- The dimension of `zeroOfSize n` is $n$. -/
@[simp, grind =] lemma size_zeroOfSize (n : ℕ) : (zeroOfSize n : MatrixProjection A).size = n := rfl

/-- The underlying matrix of `zeroOfSize n` is $0$. -/
@[simp, grind =] lemma proj_zeroOfSize (n : ℕ) : (zeroOfSize n : MatrixProjection A).proj = 0 := rfl

/-- The level-$0$ zero projection `zeroOfSize 0` equals `zero`. -/
@[simp] lemma zeroOfSize_zero : (zeroOfSize 0 : MatrixProjection A) = zero := rfl

/-- Block-diagonal direct sums of square $*$-projection matrices preserve `IsStarProjection`. -/
lemma isStarProjection_finBlockDiag {m n : ℕ} {p : Matrix (Fin m) (Fin m) A}
    {q : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (Matrix.finBlockDiag p q) :=
  ⟨by rw [IsIdempotentElem, Matrix.finBlockDiag_mul, hp.isIdempotentElem.eq,
      hq.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_finBlockDiag,
        ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq,
            hq.isSelfAdjoint.star_eq]⟩

/-- Orthogonal block-diagonal direct sum $(m + n, p \oplus q)$ of $P = (m, p)$ and $Q = (n, q)$. -/
def blockSum (P Q : MatrixProjection A) : MatrixProjection A :=
  mk (Matrix.finBlockDiag P.proj Q.proj)
    (isStarProjection_finBlockDiag P.isStarProjection Q.isStarProjection)

/-- Definitional equation for `MatrixProjection.blockSum`. -/
lemma blockSum_def (P Q : MatrixProjection A) :
    P.blockSum Q = mk (Matrix.finBlockDiag P.proj Q.proj)
      (isStarProjection_finBlockDiag P.isStarProjection Q.isStarProjection) := rfl

/-- The dimension of `P.blockSum Q` is `P.size + Q.size`. -/
@[simp, grind =] lemma size_blockSum (P Q : MatrixProjection A) :
    (P.blockSum Q).size = P.size + Q.size := rfl

/-- The underlying matrix of `P.blockSum Q` is `Matrix.finBlockDiag P.proj Q.proj`. -/
@[simp, grind =] lemma proj_blockSum (P Q : MatrixProjection A) :
    (P.blockSum Q).proj = Matrix.finBlockDiag P.proj Q.proj := rfl

/-- Zero-pad $P = (m, p)$ by $k$ lower-right zero rows/columns to $(m + k, p \oplus 0_k)$. -/
def pad (P : MatrixProjection A) (k : ℕ) : MatrixProjection A :=
  mk (Matrix.finBlockDiag P.proj (0 : Matrix (Fin k) (Fin k) A))
    (isStarProjection_finBlockDiag P.isStarProjection (.zero _))

/-- Definitional equation for `MatrixProjection.pad`. -/
lemma pad_def (P : MatrixProjection A) (k : ℕ) :
    P.pad k = mk (Matrix.finBlockDiag P.proj (0 : Matrix (Fin k) (Fin k) A))
      (isStarProjection_finBlockDiag P.isStarProjection (.zero _)) := rfl

/-- The dimension of `P.pad k` is `P.size + k`. -/
@[simp, grind =] lemma size_pad (P : MatrixProjection A) (k) : (P.pad k).size = P.size + k := rfl

/-- The underlying matrix of `P.pad k` is $P.\mathrm{proj} \oplus 0_k$. -/
@[simp, grind =] lemma proj_pad (P : MatrixProjection A) (k : ℕ) :
    (P.pad k).proj = Matrix.finBlockDiag P.proj (0 : Matrix (Fin k) (Fin k) A) := rfl

/-- Zero-padding by $k$ coincides with block-summing with `zeroOfSize k`. -/
lemma pad_eq_blockSum_zeroOfSize (P : MatrixProjection A) (k : ℕ) :
    P.pad k = P.blockSum (zeroOfSize k) := rfl

/-- Zero-pad $P = (m, p)$ ($m \le N$) to an $N \times N$ matrix projection. -/
def padTo (P : MatrixProjection A) (N : ℕ) (h : P.size ≤ N) : MatrixProjection A :=
  (P.pad (N - P.size)).castSize (Nat.add_sub_of_le h)

/-- Definitional equation for `MatrixProjection.padTo`. -/
lemma padTo_def (P : MatrixProjection A) (N : ℕ) (h : P.size ≤ N) :
    P.padTo N h = (P.pad (N - P.size)).castSize (Nat.add_sub_of_le h) := rfl

/-- The dimension of `P.padTo N h` is $N$. -/
@[simp, grind =] lemma size_padTo (P : MatrixProjection A) (N : ℕ) (h : P.size ≤ N) :
    (P.padTo N h).size = N := rfl

/-- The underlying matrix of `P.padTo N h` is the reindexed matrix of `P.pad (N - P.size)`. -/
@[simp, grind =] lemma proj_padTo (P : MatrixProjection A) (N : ℕ) (h : P.size ≤ N) :
    (P.padTo N h).proj =
      Matrix.reindex (finCongr (Nat.add_sub_of_le h)) (finCongr (Nat.add_sub_of_le h))
        (P.pad (N - P.size)).proj := rfl

/-- Entrywise application of a $*$-homomorphism preserves matrix $*$-projections. -/
lemma isStarProjection_map_matrix {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) {n : ℕ} {p : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) :
    IsStarProjection (p.map φ) :=
  ⟨by rw [IsIdempotentElem, ← Matrix.map_mul, hp.isIdempotentElem.eq],
   by rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, ← Matrix.conjTranspose_map φ (map_star φ),
        ← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq]⟩

/-- Entrywise pushforward of a matrix projection along $\varphi : A \to B$. -/
def map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (φ : F) (P : MatrixProjection A) : MatrixProjection B :=
  mk (P.proj.map φ) (isStarProjection_map_matrix φ P.isStarProjection)

/-- Definitional equation for `MatrixProjection.map`. -/
lemma map_def {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (φ : F) (P : MatrixProjection A) :
    P.map φ = mk (P.proj.map φ) (isStarProjection_map_matrix φ P.isStarProjection) := rfl

/-- Pushing forward along $\varphi$ preserves matrix projection size. -/
@[simp, grind =] lemma size_map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) (P : MatrixProjection A) : (P.map φ).size = P.size := rfl

/-- Pushing forward along $\varphi$ maps the underlying matrix entrywise by $\varphi$. -/
@[simp, grind =] lemma proj_map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) (P : MatrixProjection A) : (P.map φ).proj = P.proj.map φ := rfl

/-- Pushing forward `MatrixProjection.zero` yields `MatrixProjection.zero`. -/
@[simp] lemma map_zero {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) : (zero : MatrixProjection A).map φ = zero :=
  eq_of_size_eq rfl fun i _ ↦ i.elim0

/-- Pushing forward along $\varphi$ commutes with `MatrixProjection.blockSum`. -/
@[simp] lemma map_blockSum {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) (P Q : MatrixProjection A) :
    (P.blockSum Q).map φ = (P.map φ).blockSum (Q.map φ) :=
  eq_of_size_eq rfl fun i j ↦ by
    change ((Matrix.finBlockDiag P.proj Q.proj).map φ) i j =
      Matrix.finBlockDiag (P.proj.map φ) (Q.proj.map φ) i j
    rw [Matrix.map_finBlockDiag]

end NonUnitalNonAssocSemiring

section Unital
/-- Level-$1$ unit matrix projection $(1, \mathrm{diag}(1_A))$ over a unital $*$-semiring $A$. -/
def unit (A : Type*) [Semiring A] [StarRing A] : MatrixProjection A := ofLevelOne (1 : A) (.one A)

/-- Definitional equation for `MatrixProjection.unit`. -/
lemma unit_def (A : Type*) [Semiring A] [StarRing A] : unit A = ofLevelOne (1 : A) (.one A) := rfl

/-- The dimension of `MatrixProjection.unit A` is $1$. -/
@[simp, grind =] lemma size_unit (A : Type*) [Semiring A] [StarRing A] : (unit A).size = 1 := rfl

/-- The underlying matrix of `MatrixProjection.unit A` is the $1 \times 1$ identity matrix. -/
@[simp, grind =] lemma proj_unit (A : Type*) [Semiring A] [StarRing A] :
    (unit A).proj = (1 : Matrix (Fin 1) (Fin 1) A) := by
  change Matrix.of (fun _ _ : Fin 1 ↦ (1 : A)) = (1 : Matrix (Fin 1) (Fin 1) A)
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
end Unital

end MatrixProjection

/-! ### Stabilized Murray–von Neumann Equivalence -/

/-- Stabilized Murray–von Neumann equivalence $P \sim_{\mathrm{st}} Q$: existence of
$V \in \mathrm{M}_{n \times m}(A)$ with $V^* V = p$ and $V V^* = q$. -/
def StablyEquiv {A : Type*} [Mul A] [AddCommMonoid A] [Star A]
    (P Q : MatrixProjection A) : Prop :=
  ∃ V : Matrix (Fin Q.size) (Fin P.size) A, Vᴴ * V = P.proj ∧ V * Vᴴ = Q.proj

/-- Definitional equation for `StarProjection.StablyEquiv`. -/
lemma stablyEquiv_def {A : Type*} [Mul A] [AddCommMonoid A] [Star A] (P Q : MatrixProjection A) :
    StablyEquiv P Q =
      (∃ V : Matrix (Fin Q.size) (Fin P.size) A, Vᴴ * V = P.proj ∧ V * Vᴴ = Q.proj) := rfl

/-- Defining equivalence for `StarProjection.StablyEquiv` ($P \sim_{\mathrm{st}} Q$). -/
@[grind =] lemma stablyEquiv_iff {A : Type*} [Mul A] [AddCommMonoid A] [Star A]
    {P Q : MatrixProjection A} : StablyEquiv P Q ↔
      ∃ V : Matrix (Fin Q.size) (Fin P.size) A, Vᴴ * V = P.proj ∧ V * Vᴴ = Q.proj := Iff.rfl

/-- At common dimension $n$, `StablyEquiv` coincides with `MurrayVonNeumannEquiv`. -/
lemma stablyEquiv_mk_iff_murrayVonNeumannEquiv {A : Type*} [Mul A] [AddCommMonoid A] [Star A]
    {n : ℕ} {p q : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    StablyEquiv (MatrixProjection.mk p hp) (MatrixProjection.mk q hq) ↔
      MurrayVonNeumannEquiv p q := Iff.rfl

section Equivalence
variable {A B : Type*}
/-- Reflexivity of stabilized Murray–von Neumann equivalence, witnessed by $V = p$. -/
theorem StablyEquiv.refl [Mul A] [AddCommMonoid A] [Star A] (P : MatrixProjection A) :
    StablyEquiv P P :=
  ⟨P.proj, by rw [P.conjTranspose_proj, P.proj_mul_proj],
    by rw [P.conjTranspose_proj, P.proj_mul_proj]⟩

/-- Symmetry of stabilized Murray–von Neumann equivalence, witnessed by $V^*$. -/
theorem StablyEquiv.symm [Mul A] [AddCommMonoid A] [InvolutiveStar A]
    {P Q : MatrixProjection A} (h : StablyEquiv P Q) : StablyEquiv Q P := by
  rcases h with ⟨V, hVP, hVQ⟩
  exact ⟨Vᴴ, by rw [Matrix.conjTranspose_conjTranspose, hVQ],
    by rw [Matrix.conjTranspose_conjTranspose, hVP]⟩

/-- Symmetry equivalence for stabilized Murray–von Neumann equivalence. -/
lemma stablyEquiv_comm [Mul A] [AddCommMonoid A] [InvolutiveStar A]
    {P Q : MatrixProjection A} : StablyEquiv P Q ↔ StablyEquiv Q P :=
  ⟨StablyEquiv.symm, StablyEquiv.symm⟩

private lemma finBlockDiag_assoc_apply [Zero A] {m n r : ℕ} (p : Matrix (Fin m) (Fin m) A)
    (q : Matrix (Fin n) (Fin n) A) (s : Matrix (Fin r) (Fin r) A)
    (hassoc : (m + n) + r = m + (n + r)) (i j : Fin (m + (n + r))) :
    Matrix.finBlockDiag (Matrix.finBlockDiag p q) s (i.cast hassoc.symm) (j.cast hassoc.symm) =
      Matrix.finBlockDiag p (Matrix.finBlockDiag q s) i j := by
  have hc1 : ∀ a : Fin m, (Fin.castAdd (n + r) a).cast hassoc.symm =
      Fin.castAdd r (Fin.castAdd n a) := fun _ ↦ by ext; simp
  have hc2 : ∀ b : Fin n, (Fin.natAdd m (Fin.castAdd r b)).cast hassoc.symm =
      Fin.castAdd r (Fin.natAdd m b) := fun _ ↦ by ext; simp
  have hc3 : ∀ c : Fin r, (Fin.natAdd m (Fin.natAdd n c)).cast hassoc.symm =
      Fin.natAdd (m + n) c := fun _ ↦ by ext; simp [Nat.add_assoc]
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ Fin.addCases (fun i₂₁ ↦ ?_) (fun i₂₂ ↦ ?_) i₂) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ Fin.addCases (fun j₂₁ ↦ ?_) (fun j₂₂ ↦ ?_) j₂) j <;>
    simp [hc1, hc2, hc3]

section NonUnitalSemiring
variable [NonUnitalSemiring A] [StarRing A] [NonUnitalSemiring B] [StarRing B]
/-- Rectangular normalization: if $V^* V = p$ and $V V^* = q$, then $W \coloneqq q V p$ satisfies
$W^* W = p$, $W W^* = q$, $q W = W$, and $W p = W$. -/
theorem normalized_rect_witness {P Q : MatrixProjection A}
    {V : Matrix (Fin Q.size) (Fin P.size) A} (hVP : Vᴴ * V = P.proj) (hVQ : V * Vᴴ = Q.proj) :
    let W := Q.proj * V * P.proj
    Wᴴ * W = P.proj ∧ W * Wᴴ = Q.proj ∧ Q.proj * W = W ∧ W * P.proj = W := by
  intro W
  refine ⟨?_, ?_, by dsimp [W]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Q.proj_mul_proj],
    by dsimp [W]; rw [Matrix.mul_assoc, P.proj_mul_proj]⟩
  · dsimp [W]
    calc (Q.proj * V * P.proj)ᴴ * (Q.proj * V * P.proj)
        = P.proj * (Vᴴ * ((Q.proj * Q.proj) * V)) * P.proj := by
          simp only [Matrix.conjTranspose_mul, P.conjTranspose_proj, Q.conjTranspose_proj,
            Matrix.mul_assoc]
      _ = P.proj * ((Vᴴ * V) * (Vᴴ * V)) * P.proj := by
          rw [Q.proj_mul_proj, ← hVQ]; simp only [Matrix.mul_assoc]
      _ = P.proj := by rw [hVP, P.proj_mul_proj, P.proj_mul_proj, P.proj_mul_proj]
  · dsimp [W]
    calc (Q.proj * V * P.proj) * (Q.proj * V * P.proj)ᴴ
        = Q.proj * (V * ((P.proj * P.proj) * Vᴴ)) * Q.proj := by
          simp only [Matrix.conjTranspose_mul, P.conjTranspose_proj, Q.conjTranspose_proj,
            Matrix.mul_assoc]
      _ = Q.proj * ((V * Vᴴ) * (V * Vᴴ)) * Q.proj := by
          rw [P.proj_mul_proj, ← hVP]; simp only [Matrix.mul_assoc]
      _ = Q.proj := by rw [hVQ, Q.proj_mul_proj, Q.proj_mul_proj, Q.proj_mul_proj]

/-- Transitivity of `StablyEquiv` over any non-unital $*$-semiring via $W_2 W_1$. -/
theorem StablyEquiv.trans {P Q R : MatrixProjection A}
    (hPQ : StablyEquiv P Q) (hQR : StablyEquiv Q R) : StablyEquiv P R := by
  rcases hPQ with ⟨V₁, hV₁P, hV₁Q⟩; rcases hQR with ⟨V₂, hV₂Q, hV₂R⟩
  obtain ⟨hW₁P, hW₁Q, hQW₁, _⟩ := normalized_rect_witness hV₁P hV₁Q
  obtain ⟨hW₂Q, hW₂R, _, hW₂Q_right⟩ := normalized_rect_witness hV₂Q hV₂R
  set W₁ := Q.proj * V₁ * P.proj; set W₂ := R.proj * V₂ * Q.proj
  refine ⟨W₂ * W₁, ?_, ?_⟩
  · calc (W₂ * W₁)ᴴ * (W₂ * W₁) = W₁ᴴ * ((W₂ᴴ * W₂) * W₁) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = P.proj := by rw [hW₂Q, hQW₁, hW₁P]
  · calc (W₂ * W₁) * (W₂ * W₁)ᴴ = W₂ * ((W₁ * W₁ᴴ) * W₂ᴴ) := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = R.proj := by rw [hW₁Q, ← Matrix.mul_assoc, hW₂Q_right, hW₂R]

variable (A) in
/-- Equivalence relation (`Setoid`) on `MatrixProjection A` given by `StablyEquiv`. -/
def matrixProjectionSetoid : Setoid (MatrixProjection A) where
  r := StablyEquiv
  iseqv := { refl := StablyEquiv.refl, symm := StablyEquiv.symm, trans := StablyEquiv.trans }

/-- The setoid relation of `matrixProjectionSetoid A` is `StablyEquiv`. -/
@[simp, grind =] lemma matrixProjectionSetoid_rel_iff {P Q : MatrixProjection A} :
    @HasEquiv.Equiv (MatrixProjection A) (@instHasEquivOfSetoid _ (matrixProjectionSetoid A)) P Q ↔
      StablyEquiv P Q := Iff.rfl

/-- Compatibility of `StablyEquiv` with dimension casting `MatrixProjection.castSize`. -/
lemma stablyEquiv_castSize (P : MatrixProjection A) {N : ℕ} (h : P.size = N) :
    StablyEquiv P (P.castSize h) := by
  let e := finCongr h
  refine ⟨P.proj.submatrix e.symm id, ?_, ?_⟩
  · change P.projᴴ.submatrix id e.symm * P.proj.submatrix e.symm id = P.proj
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, P.conjTranspose_proj, P.proj_mul_proj]
  · change P.proj.submatrix e.symm (Equiv.refl _) * P.projᴴ.submatrix (Equiv.refl _) e.symm =
      Matrix.reindex e e P.proj
    rw [Matrix.submatrix_mul_equiv, P.conjTranspose_proj, P.proj_mul_proj]; rfl

private def padRow {m k : ℕ} (p : Matrix (Fin m) (Fin m) A) : Matrix (Fin (m + k)) (Fin m) A :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ p i₁ j) (fun _ ↦ 0) i

private lemma padRow_conjTranspose_mul_self {m k : ℕ} (p : Matrix (Fin m) (Fin m) A) :
    (padRow (k := k) p)ᴴ * padRow (k := k) p = pᴴ * p := by
  ext i j; simp [padRow, Matrix.mul_apply, Fin.sum_univ_add]

private lemma padRow_mul_conjTranspose_self {m k : ℕ} (p : Matrix (Fin m) (Fin m) A) :
    padRow (k := k) p * (padRow (k := k) p)ᴴ =
      Matrix.finBlockDiag (p * pᴴ) (0 : Matrix (Fin k) (Fin k) A) := by
  ext i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;> simp [padRow, Matrix.mul_apply]

/-- Zero-padding equivalence $(m, p) \sim_{\mathrm{st}} (m + k, p \oplus 0_k)$. -/
theorem stablyEquiv_pad (P : MatrixProjection A) (k : ℕ) : StablyEquiv P (P.pad k) :=
  ⟨padRow (k := k) P.proj,
    by change (padRow (k := k) P.proj)ᴴ * padRow (k := k) P.proj = P.proj
       rw [padRow_conjTranspose_mul_self, P.conjTranspose_proj, P.proj_mul_proj],
    by change padRow (k := k) P.proj * (padRow (k := k) P.proj)ᴴ =
         Matrix.finBlockDiag P.proj (0 : Matrix (Fin k) (Fin k) A)
       rw [padRow_mul_conjTranspose_self, P.conjTranspose_proj, P.proj_mul_proj]⟩

/-- Zero-padding to any ambient level $N \ge m$ preserves stabilized equivalence class. -/
lemma stablyEquiv_padTo (P : MatrixProjection A) (N : ℕ) (h : P.size ≤ N) :
    StablyEquiv P (P.padTo N h) :=
  (stablyEquiv_pad P (N - P.size)).trans
    (stablyEquiv_castSize (P.pad (N - P.size)) (Nat.add_sub_of_le h))

/-- Every $m \times m$ zero matrix projection $(m, 0_m)$ is stably equivalent to $(0, 0_0)$. -/
theorem stablyEquiv_zero (m : ℕ) :
    StablyEquiv (MatrixProjection.zeroOfSize m : MatrixProjection A) MatrixProjection.zero := by
  let V0 : Matrix (Fin 0) (Fin m) A := 0
  exact ⟨V0, by change V0ᴴ * V0 = (0 : Matrix (Fin m) (Fin m) A); simp [V0],
    Matrix.ext fun i _ ↦ i.elim0⟩

/-- A matrix projection is stably equivalent to `MatrixProjection.zero` iff its matrix is zero. -/
@[simp] lemma stablyEquiv_zero_right_iff {P : MatrixProjection A} :
    StablyEquiv P MatrixProjection.zero ↔ P.proj = 0 := by
  refine ⟨fun ⟨V, hVP, _⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · have hV0 : V = 0 := Matrix.ext fun i _ ↦ i.elim0
    rw [← hVP, hV0, Matrix.conjTranspose_zero, Matrix.mul_zero]
  · have hP : P = MatrixProjection.zeroOfSize P.size :=
      MatrixProjection.eq_of_size_eq rfl fun i j ↦ by rw [h0]; rfl
    rw [hP]; exact stablyEquiv_zero P.size

/-- `MatrixProjection.zero` is stably equivalent to $Q$ iff $Q$'s matrix is zero. -/
@[simp] lemma stablyEquiv_zero_left_iff {Q : MatrixProjection A} :
    StablyEquiv MatrixProjection.zero Q ↔ Q.proj = 0 :=
  stablyEquiv_comm.trans stablyEquiv_zero_right_iff

/-- Universal padded square-matrix characterization: $P \sim_{\mathrm{st}} Q$ iff `P.padTo N hm` and
`Q.padTo N hn` are Murray–von Neumann equivalent in $\mathrm{M}_N(A)$ for all $N \ge \max(m, n)$. -/
theorem stablyEquiv_iff_forall_murrayVonNeumannEquiv_padTo {P Q : MatrixProjection A} :
    StablyEquiv P Q ↔
      ∀ (N : ℕ) (hm : P.size ≤ N) (hn : Q.size ≤ N),
        MurrayVonNeumannEquiv (P.padTo N hm).proj (Q.padTo N hn).proj := by
  refine ⟨fun h N hm hn ↦
    (stablyEquiv_padTo P N hm).symm.trans (h.trans (stablyEquiv_padTo Q N hn)), fun h ↦ ?_⟩
  have hpad : StablyEquiv (P.padTo (max P.size Q.size) (le_max_left _ _))
      (Q.padTo (max P.size Q.size) (le_max_right _ _)) := h _ _ _
  exact (stablyEquiv_padTo P _ (le_max_left _ _)).trans
    (hpad.trans (stablyEquiv_padTo Q _ (le_max_right _ _)).symm)

/-- Existential padded square-matrix characterization: $P \sim_{\mathrm{st}} Q$ iff `P.padTo N hm`
and `Q.padTo N hn` are Murray–von Neumann equivalent in $\mathrm{M}_N(A)$ for some $N \ge m, n$. -/
theorem stablyEquiv_iff_exists_murrayVonNeumannEquiv_padTo {P Q : MatrixProjection A} :
    StablyEquiv P Q ↔
      ∃ (N : ℕ) (hm : P.size ≤ N) (hn : Q.size ≤ N),
        MurrayVonNeumannEquiv (P.padTo N hm).proj (Q.padTo N hn).proj := by
  refine ⟨fun h ↦ ⟨max P.size Q.size, le_max_left _ _, le_max_right _ _,
    stablyEquiv_iff_forall_murrayVonNeumannEquiv_padTo.mp h _ _ _⟩, ?_⟩
  rintro ⟨N, hm, hn, hN⟩
  have hpad : StablyEquiv (P.padTo N hm) (Q.padTo N hn) := hN
  exact (stablyEquiv_padTo P N hm).trans (hpad.trans (stablyEquiv_padTo Q N hn).symm)

/-- Orthogonal block sums respect `StablyEquiv` in both arguments, witnessed by $V_1 \oplus V_2$. -/
theorem StablyEquiv.blockSum {P₁ P₂ Q₁ Q₂ : MatrixProjection A}
    (h₁ : StablyEquiv P₁ Q₁) (h₂ : StablyEquiv P₂ Q₂) :
    StablyEquiv (P₁.blockSum P₂) (Q₁.blockSum Q₂) := by
  rcases h₁ with ⟨V₁, hV₁P, hV₁Q⟩; rcases h₂ with ⟨V₂, hV₂P, hV₂Q⟩
  exact ⟨Matrix.finBlockDiag V₁ V₂,
    by change (Matrix.finBlockDiag V₁ V₂)ᴴ * Matrix.finBlockDiag V₁ V₂ =
         Matrix.finBlockDiag P₁.proj P₂.proj
       rw [Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul, hV₁P, hV₂P],
    by change Matrix.finBlockDiag V₁ V₂ * (Matrix.finBlockDiag V₁ V₂)ᴴ =
         Matrix.finBlockDiag Q₁.proj Q₂.proj
       rw [Matrix.conjTranspose_finBlockDiag, Matrix.finBlockDiag_mul, hV₁Q, hV₂Q]⟩

/-- Left zero identity $(0 + m, 0_0 \oplus p) \sim_{\mathrm{st}} (m, p)$ for block sums. -/
lemma stablyEquiv_zero_blockSum (P : MatrixProjection A) :
    StablyEquiv (MatrixProjection.zero.blockSum P) P := by
  have hz : P.size = 0 + P.size := (Nat.zero_add P.size).symm
  suffices MatrixProjection.zero.blockSum P = P.castSize hz from
    this ▸ (stablyEquiv_castSize P hz).symm
  refine MatrixProjection.eq_of_size_eq rfl ?_
  change ∀ i j : Fin (0 + P.size), Matrix.finBlockDiag (0 : Matrix (Fin 0) (Fin 0) A) P.proj i j =
    P.proj (i.cast hz.symm) (j.cast hz.symm)
  exact fun i j ↦ Fin.addCases (fun i₀ ↦ i₀.elim0)
    (fun i₁ ↦ Fin.addCases (fun j₀ ↦ j₀.elim0) (fun j₁ ↦ by
    rw [show (Fin.natAdd 0 i₁).cast hz.symm = i₁ from Fin.ext (by simp),
      show (Fin.natAdd 0 j₁).cast hz.symm = j₁ from Fin.ext (by simp),
      Matrix.finBlockDiag_natAdd_natAdd]) j) i

/-- Right zero identity $(m + 0, p \oplus 0_0) \sim_{\mathrm{st}} (m, p)$ for block sums. -/
lemma stablyEquiv_blockSum_zero (P : MatrixProjection A) :
    StablyEquiv (P.blockSum MatrixProjection.zero) P := (stablyEquiv_pad P 0).symm

private def blockSwap {m n : ℕ} (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin (n + m)) (Fin (m + n)) A :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 q p 0)

private lemma blockSwap_conjTranspose {m n : ℕ} {p : Matrix (Fin m) (Fin m) A}
    {q : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (blockSwap p q)ᴴ = blockSwap q p := by
  have hp' : pᴴ = p := hp.isSelfAdjoint.star_eq; have hq' : qᴴ = q := hq.isSelfAdjoint.star_eq
  simp [blockSwap, Matrix.fromBlocks_conjTranspose, hp', hq']

private lemma blockSwap_conjTranspose_mul_self {m n : ℕ} {p : Matrix (Fin m) (Fin m) A}
    {q : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (blockSwap p q)ᴴ * blockSwap p q = Matrix.finBlockDiag p q := by
  rw [blockSwap_conjTranspose hp hq]; dsimp [blockSwap]; rw [Matrix.finBlockDiag_def]; dsimp
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp [hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]

private lemma blockSwap_mul_conjTranspose_self {m n : ℕ} {p : Matrix (Fin m) (Fin m) A}
    {q : Matrix (Fin n) (Fin n) A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    blockSwap p q * (blockSwap p q)ᴴ = Matrix.finBlockDiag q p := by
  have h := blockSwap_conjTranspose_mul_self hq hp
  rwa [blockSwap_conjTranspose hq hp, ← blockSwap_conjTranspose hp hq] at h

/-- Unconditional commutativity $(m + n, p \oplus q) \sim_{\mathrm{st}} (n + m, q \oplus p)$ via
$\begin{psmallmatrix} 0 & q \\ p & 0 \end{psmallmatrix}$. -/
theorem stablyEquiv_blockSum_comm (P Q : MatrixProjection A) :
    StablyEquiv (P.blockSum Q) (Q.blockSum P) :=
  ⟨blockSwap P.proj Q.proj,
    blockSwap_conjTranspose_mul_self P.isStarProjection Q.isStarProjection,
    blockSwap_mul_conjTranspose_self P.isStarProjection Q.isStarProjection⟩

/-- Associativity $((m + n) + r, (p \oplus q) \oplus s) \sim_{\mathrm{st}}
(m + (n + r), p \oplus (q \oplus s))$ of orthogonal block sums. -/
theorem stablyEquiv_blockSum_assoc (P Q R : MatrixProjection A) :
    StablyEquiv ((P.blockSum Q).blockSum R) (P.blockSum (Q.blockSum R)) := by
  have hassoc : ((P.blockSum Q).blockSum R).size = P.size + (Q.size + R.size) :=
    Nat.add_assoc P.size Q.size R.size
  have heq : ((P.blockSum Q).blockSum R).castSize hassoc = P.blockSum (Q.blockSum R) :=
    MatrixProjection.eq_of_size_eq rfl fun i j ↦
      finBlockDiag_assoc_apply P.proj Q.proj R.proj hassoc i j
  rw [← heq]; exact stablyEquiv_castSize ((P.blockSum Q).blockSum R) hassoc

/-- Entrywise application of a non-unital $*$-semiring homomorphism preserves `StablyEquiv`. -/
lemma StablyEquiv.map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] {P Q : MatrixProjection A} (h : StablyEquiv P Q) (φ : F) :
    StablyEquiv (P.map φ) (Q.map φ) := by
  rcases h with ⟨V, hVP, hVQ⟩
  exact ⟨V.map φ,
    by change (V.map φ)ᴴ * V.map φ = P.proj.map φ
       rw [← Matrix.conjTranspose_map φ (map_star φ), ← Matrix.map_mul, hVP],
    by change V.map φ * (V.map φ)ᴴ = Q.proj.map φ
       rw [← Matrix.conjTranspose_map φ (map_star φ), ← Matrix.map_mul, hVQ]⟩

end NonUnitalSemiring
end Equivalence

/-! ### Stabilized Projection Monoid $\mathcal{V}(A)$ -/

/-- The stabilized projection monoid $\mathcal{V}(A)$ of a (possibly non-unital) $*$-semiring $A$,
defined as the quotient of `MatrixProjection A` by `StablyEquiv`. -/
def ProjectionMonoid (A : Type*) [NonUnitalSemiring A] [StarRing A] : Type _ :=
  Quotient (matrixProjectionSetoid A)

namespace ProjectionMonoid

section NonUnitalSemiring
variable {A B C : Type*} [NonUnitalSemiring A] [StarRing A]
  [NonUnitalSemiring B] [StarRing B] [NonUnitalSemiring C] [StarRing C]
/-- Quotient class $[P] \in \mathcal{V}(A)$ of a matrix projection $P$. -/
def mk (P : MatrixProjection A) : ProjectionMonoid A := Quotient.mk (matrixProjectionSetoid A) P

/-- Definitional equation for `ProjectionMonoid.mk`. -/
lemma mk_def (P : MatrixProjection A) : mk P = Quotient.mk (matrixProjectionSetoid A) P := rfl

/-- Quotient class $[n, p] \in \mathcal{V}(A)$ of $p \in \mathcal{P}(\mathrm{M}_n(A))$. -/
def ofProj {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    ProjectionMonoid A := mk (MatrixProjection.mk p hp)

/-- Definitional equation for `ProjectionMonoid.ofProj`. -/
lemma ofProj_def {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    ofProj p hp = mk (MatrixProjection.mk p hp) := rfl

/-- Evaluating `ProjectionMonoid.mk` on `MatrixProjection.mk p hp` yields `ofProj p hp`. -/
@[simp] lemma mk_mk {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    mk (MatrixProjection.mk p hp) = ofProj p hp := rfl

/-- Induction principle on `ProjectionMonoid A` reducing to `MatrixProjection A` representatives. -/
@[elab_as_elim]
lemma ind {motive : ProjectionMonoid A → Prop} (h : ∀ P : MatrixProjection A, motive (mk P))
    (x : ProjectionMonoid A) : motive x := Quotient.ind h x

/-- Surjectivity of the quotient map `ProjectionMonoid.mk`. -/
lemma mk_surjective : Function.Surjective (mk : MatrixProjection A → ProjectionMonoid A) :=
  Quotient.mk_surjective

/-- Exact equality criterion $[P] = [Q] \iff P \sim_{\mathrm{st}} Q$ in $\mathcal{V}(A)$. -/
@[simp, grind =] lemma mk_eq_mk_iff {P Q : MatrixProjection A} : mk P = mk Q ↔ StablyEquiv P Q :=
  Quotient.eq

/-- Two matrix projections represent the same class in $\mathcal{V}(A)$ iff they are stably
equivalent. -/
@[simp, grind =] lemma ofProj_eq_ofProj_iff {m n : ℕ} {p : Matrix (Fin m) (Fin m) A}
    {q : Matrix (Fin n) (Fin n) A} {hp : IsStarProjection p} {hq : IsStarProjection q} :
    ofProj p hp = ofProj q hq ↔
      StablyEquiv (MatrixProjection.mk p hp) (MatrixProjection.mk q hq) := Quotient.eq

/-- Zero element $[0, 0_0] \in \mathcal{V}(A)$. -/
instance instZero : Zero (ProjectionMonoid A) := ⟨mk MatrixProjection.zero⟩

/-- Addition on $\mathcal{V}(A)$ induced by orthogonal block direct sum $(m + n, p \oplus q)$. -/
instance instAdd : Add (ProjectionMonoid A) :=
  ⟨Quotient.map₂ MatrixProjection.blockSum fun _ _ h₁ _ _ h₂ ↦ h₁.blockSum h₂⟩

/-- Unconditional `AddCommMonoid` structure on $\mathcal{V}(A)$ with neutral element $[0, 0_0]$ and
addition induced by orthogonal block direct sum $(m + n, p \oplus q)$. -/
instance instAddCommMonoid : AddCommMonoid (ProjectionMonoid A) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun P Q R ↦
    Quotient.sound (stablyEquiv_blockSum_assoc P Q R)
  zero_add x := Quotient.inductionOn x fun P ↦ Quotient.sound (stablyEquiv_zero_blockSum P)
  add_zero x := Quotient.inductionOn x fun P ↦ Quotient.sound (stablyEquiv_blockSum_zero P)
  add_comm x y := Quotient.inductionOn₂ x y fun P Q ↦ Quotient.sound (stablyEquiv_blockSum_comm P Q)
  nsmul := nsmulRec

/-- The class of `MatrixProjection.zero` is `0` in `ProjectionMonoid A`. -/
@[simp, grind =] lemma mk_zero : mk (MatrixProjection.zero : MatrixProjection A) = 0 := rfl

/-- The class of `0 : MatrixProjection A` is `0` in `ProjectionMonoid A`. -/
lemma mk_zero_val : mk (0 : MatrixProjection A) = 0 := rfl

/-- The class of a block sum equals the sum of classes in `ProjectionMonoid A`. -/
@[simp, grind =] lemma mk_blockSum (P Q : MatrixProjection A) :
    mk (P.blockSum Q) = mk P + mk Q := rfl

/-- Dimension casting preserves the class in `ProjectionMonoid A`. -/
@[simp] lemma mk_castSize (P : MatrixProjection A) {N : ℕ} (h : P.size = N) :
    mk (P.castSize h) = mk P := (mk_eq_mk_iff.mpr (stablyEquiv_castSize P h)).symm

/-- Zero-padding preserves the class in `ProjectionMonoid A`. -/
@[simp] lemma mk_pad (P : MatrixProjection A) (k : ℕ) :
    mk (P.pad k) = mk P := (mk_eq_mk_iff.mpr (stablyEquiv_pad P k)).symm

/-- Zero-padding to an ambient level $N \ge P.\mathrm{size}$ preserves the class in
`ProjectionMonoid A`. -/
@[simp] lemma mk_padTo (P : MatrixProjection A) (N : ℕ) (h : P.size ≤ N) :
    mk (P.padTo N h) = mk P := (mk_eq_mk_iff.mpr (stablyEquiv_padTo P N h)).symm

/-- Every $n \times n$ zero projection represents `0` in `ProjectionMonoid A`. -/
@[simp, grind =] lemma ofProj_zero (n : ℕ) :
    ofProj (0 : Matrix (Fin n) (Fin n) A) (.zero _) = 0 := mk_eq_mk_iff.mpr (stablyEquiv_zero n)

/-- A matrix projection represents `0` in `ProjectionMonoid A` iff its underlying matrix is zero. -/
@[simp, grind =] lemma mk_eq_zero_iff {P : MatrixProjection A} :
    mk P = 0 ↔ P.proj = 0 := mk_eq_mk_iff.trans stablyEquiv_zero_right_iff

/-- A matrix projection `ofProj p hp` vanishes in `ProjectionMonoid A` iff $p = 0$. -/
@[simp, grind =] lemma ofProj_eq_zero_iff {n : ℕ} {p : Matrix (Fin n) (Fin n) A}
    {hp : IsStarProjection p} : ofProj p hp = 0 ↔ p = 0 := mk_eq_zero_iff

/-- The class of a block-diagonal projection `Matrix.finBlockDiag p q` is the sum of classes. -/
lemma ofProj_finBlockDiag {m n : ℕ} (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) A)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ofProj (Matrix.finBlockDiag p q) (MatrixProjection.isStarProjection_finBlockDiag hp hq) =
      ofProj p hp + ofProj q hq := rfl

/-- Padding $p$ by a $k \times k$ lower-right zero block preserves its class `ofProj p hp`. -/
@[simp] lemma ofProj_pad {m : ℕ} (p : Matrix (Fin m) (Fin m) A) (hp : IsStarProjection p) (k : ℕ) :
    ofProj (Matrix.finBlockDiag p (0 : Matrix (Fin k) (Fin k) A))
        (MatrixProjection.isStarProjection_finBlockDiag hp (.zero _)) =
      ofProj p hp := mk_pad (MatrixProjection.mk p hp) k

/-- Same-size Murray–von Neumann equivalent projections have equal classes in
`ProjectionMonoid A`. -/
lemma ofProj_eq_of_murrayVonNeumannEquiv {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    {hp : IsStarProjection p} {hq : IsStarProjection q} (h : MurrayVonNeumannEquiv p q) :
    ofProj p hp = ofProj q hq := ofProj_eq_ofProj_iff.mpr h

private def rowPair {n : ℕ} (p q : Matrix (Fin n) (Fin n) A) : Matrix (Fin n) (Fin (n + n)) A :=
  Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ p i j₁) (fun j₂ ↦ q i j₂) j

private lemma rowPair_conjTranspose_mul_self {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    (rowPair p q)ᴴ * rowPair p q = Matrix.finBlockDiag p q := by
  have hqp : q * p = 0 := mul_eq_zero_symm_of_isStarProjection hp hq hpq
  have hp' : pᴴ = p := hp.isSelfAdjoint.star_eq; have hq' : qᴴ = q := hq.isSelfAdjoint.star_eq
  refine Matrix.ext fun i j ↦ Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rowPair, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right, Matrix.finBlockDiag_castAdd_castAdd,
      Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_natAdd_castAdd,
      Matrix.finBlockDiag_natAdd_natAdd]
  · exact congrFun (congrFun (hp'.symm ▸ hp.isIdempotentElem.eq : pᴴ * p = p) i₁) j₁
  · exact congrFun (congrFun (hp'.symm ▸ hpq : pᴴ * q = 0) i₁) j₂
  · exact congrFun (congrFun (hq'.symm ▸ hqp : qᴴ * p = 0) i₂) j₁
  · exact congrFun (congrFun (hq'.symm ▸ hq.isIdempotentElem.eq : qᴴ * q = q) i₂) j₂

private lemma rowPair_mul_conjTranspose_self {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    rowPair p q * (rowPair p q)ᴴ = p + q := by
  have hp' : pᴴ = p := hp.isSelfAdjoint.star_eq; have hq' : qᴴ = q := hq.isSelfAdjoint.star_eq
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_add]
  have h1 : (∑ k : Fin n, rowPair p q i (Fin.castAdd n k) *
      (rowPair p q)ᴴ (Fin.castAdd n k) j) = (p * pᴴ) i j := by simp [rowPair, Matrix.mul_apply]
  have h2 : (∑ k : Fin n, rowPair p q i (Fin.natAdd n k) *
      (rowPair p q)ᴴ (Fin.natAdd n k) j) = (q * qᴴ) i j := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [rowPair, Matrix.of_apply, Matrix.conjTranspose_apply, Fin.addCases_right]
  rw [h1, h2, hp', hq', hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, Matrix.add_apply]

/-- Orthogonal internal addition: if $p, q \in \mathcal{P}(\mathrm{M}_n(A))$ satisfy $p q = 0$,
then $[n, p + q] = [n, p] + [n, q]$ in $\mathcal{V}(A)$. -/
theorem ofProj_add_of_mul_eq_zero {n : ℕ} {p q : Matrix (Fin n) (Fin n) A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p * q = 0) :
    ofProj (p + q) (hp.add hq hpq) = ofProj p hp + ofProj q hq := by
  change mk (MatrixProjection.mk (p + q) (hp.add hq hpq)) =
    mk ((MatrixProjection.mk p hp).blockSum (MatrixProjection.mk q hq))
  exact (mk_eq_mk_iff.mpr ⟨rowPair p q, rowPair_conjTranspose_mul_self hp hq hpq,
    rowPair_mul_conjTranspose_self hp hq⟩).symm

/-! ### Functoriality, Congruence, Inner Unitary Triviality, and Binary Products -/

/-- Additive monoid homomorphism $\mathcal{V}(\varphi) : \mathcal{V}(A) \to \mathcal{V}(B)$
induced by a non-unital $*$-semiring homomorphism $\varphi : A \to B$. -/
def map {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (φ : F) : ProjectionMonoid A →+ ProjectionMonoid B where
  toFun := Quotient.map (MatrixProjection.map φ) fun _ _ h ↦ StablyEquiv.map h φ
  map_zero' := congrArg mk (MatrixProjection.map_zero φ)
  map_add' x y := Quotient.inductionOn₂ x y fun P Q ↦
    congrArg mk (MatrixProjection.map_blockSum φ P Q)

/-- Definitional equation for `ProjectionMonoid.map`. -/
lemma map_def {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    (φ : F) (x : ProjectionMonoid A) :
    map φ x = Quotient.map (MatrixProjection.map φ) (fun _ _ h ↦ StablyEquiv.map h φ) x := rfl

/-- Evaluation of `ProjectionMonoid.map` on a quotient class `mk P`. -/
@[simp, grind =] lemma map_mk {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) (P : MatrixProjection A) : map φ (mk P) = mk (P.map φ) := rfl

/-- Evaluation of `ProjectionMonoid.map` on a matrix projection class `ofProj p hp`. -/
@[simp, grind =] lemma map_ofProj {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B]
    [StarHomClass F A B] (φ : F) {n : ℕ} (p : Matrix (Fin n) (Fin n) A) (hp : IsStarProjection p) :
    map φ (ofProj p hp) =
      ofProj (p.map φ) (MatrixProjection.isStarProjection_map_matrix φ hp) := rfl

/-- Pointwise equal $*$-homomorphisms induce identical maps on `ProjectionMonoid A`. -/
lemma map_congr {F G : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] [StarHomClass F A B]
    [FunLike G A B] [NonUnitalRingHomClass G A B] [StarHomClass G A B] {φ : F} {ψ : G}
    (h : ∀ a : A, φ a = ψ a) : ProjectionMonoid.map φ = ProjectionMonoid.map ψ :=
  AddMonoidHom.ext fun x ↦
    ind (fun P ↦ congrArg mk (MatrixProjection.eq_of_size_eq rfl fun i j ↦ h (P.proj i j))) x

/-- Identity law $\mathcal{V}(\mathrm{id}_A) = \mathrm{id}_{\mathcal{V}(A)}$. -/
@[simp] theorem map_id :
    map (NonUnitalStarRingHom.id A) = AddMonoidHom.id (ProjectionMonoid A) :=
  AddMonoidHom.ext fun x ↦
    ind (fun _ ↦ congrArg mk (MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ rfl)) x

/-- Composition $\mathcal{V}(\psi \circ \varphi) = \mathcal{V}(\psi) \circ \mathcal{V}(\varphi)$. -/
@[simp] theorem map_comp (ψ : B →⋆ₙ+* C) (φ : A →⋆ₙ+* B) :
    ProjectionMonoid.map (ψ.comp φ) =
      (ProjectionMonoid.map ψ).comp (ProjectionMonoid.map φ) :=
  AddMonoidHom.ext fun x ↦
    ind (fun _ ↦ congrArg mk (MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ rfl)) x

/-- Additive monoid isomorphism $\mathcal{V}(A) \simeq_+ \mathcal{V}(B)$ induced by a $*$-ring
equivalence $e : A \simeq^{\star}_+ B$. -/
def congr (e : A ≃⋆+* B) : ProjectionMonoid A ≃+ ProjectionMonoid B where
  toFun := map e
  invFun := map e.symm
  left_inv x := ind (fun _ ↦
    congrArg mk (MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ e.symm_apply_apply _)) x
  right_inv y := ind (fun _ ↦
    congrArg mk (MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ e.apply_symm_apply _)) y
  map_add' := (map e).map_add'

/-- Underlying `AddMonoidHom` of `ProjectionMonoid.congr e` is `map e`. -/
lemma congr_def (e : A ≃⋆+* B) : (congr e).toAddMonoidHom = map e := rfl

/-- Evaluation of `ProjectionMonoid.congr e` coincides with `ProjectionMonoid.map e`. -/
@[simp, grind =] lemma congr_apply (e : A ≃⋆+* B) (x : ProjectionMonoid A) :
    congr e x = map e x := rfl

/-- Evaluation of `(ProjectionMonoid.congr e).symm` coincides with `ProjectionMonoid.map e.symm`. -/
@[grind =] lemma congr_symm_apply (e : A ≃⋆+* B) (y : ProjectionMonoid B) :
    (congr e).symm y = map e.symm y := rfl

/-- The inverse of `ProjectionMonoid.congr e` is `ProjectionMonoid.congr e.symm`. -/
@[simp] lemma congr_symm (e : A ≃⋆+* B) : (congr e).symm = congr e.symm := rfl

/-- `ProjectionMonoid.congr` sends `StarRingEquiv.refl` to `AddEquiv.refl`. -/
@[simp] lemma congr_refl :
    congr (StarRingEquiv.refl : A ≃⋆+* A) = AddEquiv.refl (ProjectionMonoid A) :=
  AddEquiv.ext fun x ↦
    ind (fun _ ↦ congrArg mk (MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ rfl)) x

/-- `ProjectionMonoid.congr` respects composition of $*$-ring equivalences. -/
@[simp] lemma congr_trans (e₁ : A ≃⋆+* B) (e₂ : B ≃⋆+* C) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  AddEquiv.ext fun x ↦
    ind (fun _ ↦ congrArg mk (MatrixProjection.eq_of_size_eq rfl fun _ _ ↦ rfl)) x

/-- Additive monoid isomorphism $\mathcal{V}(A) \simeq_+ \mathcal{V}(B)$ induced by a $*$-algebra
equivalence $e : A \simeq_{\star a}[R] B$. -/
def congrStarAlgEquiv {R : Type*} [Monoid R] [DistribMulAction R A] [DistribMulAction R B]
    (e : A ≃⋆ₐ[R] B) : ProjectionMonoid A ≃+ ProjectionMonoid B := congr e.toStarRingEquiv

/-- Definitional equation for `ProjectionMonoid.congrStarAlgEquiv`. -/
lemma congrStarAlgEquiv_def {R : Type*} [Monoid R] [DistribMulAction R A] [DistribMulAction R B]
    (e : A ≃⋆ₐ[R] B) : congrStarAlgEquiv e = congr e.toStarRingEquiv := rfl

/-- Evaluation of `ProjectionMonoid.congrStarAlgEquiv e` coincides with `map e`. -/
@[simp, grind =] lemma congrStarAlgEquiv_apply {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) (x : ProjectionMonoid A) :
    congrStarAlgEquiv e x = map e x := rfl

/-- Evaluation of `(ProjectionMonoid.congrStarAlgEquiv e).symm` coincides with `map e.symm`. -/
@[simp, grind =] lemma congrStarAlgEquiv_symm_apply {R : Type*} [Monoid R] [DistribMulAction R A]
    [DistribMulAction R B] (e : A ≃⋆ₐ[R] B) (y : ProjectionMonoid B) :
    (congrStarAlgEquiv e).symm y = map e.symm y := rfl

/-- First coordinate projection $A \times B \to A$ as a `NonUnitalStarRingHom`. -/
def fstStarRingHom : A × B →⋆ₙ+* A := ⟨⟨⟨Prod.fst, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Evaluation of `fstStarRingHom` returns the first coordinate. -/
@[simp] lemma fstStarRingHom_apply (x : A × B) : fstStarRingHom x = x.1 := rfl

/-- Second coordinate projection $A \times B \to B$ as a `NonUnitalStarRingHom`. -/
def sndStarRingHom : A × B →⋆ₙ+* B := ⟨⟨⟨Prod.snd, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- Evaluation of `sndStarRingHom` returns the second coordinate. -/
@[simp] lemma sndStarRingHom_apply (x : A × B) : sndStarRingHom x = x.2 := rfl

/-- Left coordinate inclusion $a \mapsto (a, 0)$ as a `NonUnitalStarRingHom`. -/
def inlStarRingHom : A →⋆ₙ+* A × B :=
  ⟨⟨⟨(·, 0), fun _ _ ↦ Prod.ext rfl (mul_zero 0).symm⟩, rfl,
    fun _ _ ↦ Prod.ext rfl (add_zero 0).symm⟩, fun _ ↦ Prod.ext rfl (star_zero B).symm⟩

/-- Evaluation of `inlStarRingHom` embeds $a$ as `(a, 0)`. -/
@[simp] lemma inlStarRingHom_apply (a : A) : (inlStarRingHom a : A × B) = (a, 0) := rfl

/-- Right coordinate inclusion $b \mapsto (0, b)$ as a `NonUnitalStarRingHom`. -/
def inrStarRingHom : B →⋆ₙ+* A × B :=
  ⟨⟨⟨(0, ·), fun _ _ ↦ Prod.ext (mul_zero 0).symm rfl⟩, rfl,
    fun _ _ ↦ Prod.ext (add_zero 0).symm rfl⟩, fun _ ↦ Prod.ext (star_zero A).symm rfl⟩

/-- Evaluation of `inrStarRingHom` embeds $b$ as `(0, b)`. -/
@[simp] lemma inrStarRingHom_apply (b : B) : (inrStarRingHom b : A × B) = (0, b) := rfl

/-- Canonical product isomorphism $\mathcal{V}(A \times B) \simeq_+ \mathcal{V}(A) \times
\mathcal{V}(B)$ sending $[n, (p, q)] \mapsto ([n, p], [n, q])$. -/
def prodAddEquiv : ProjectionMonoid (A × B) ≃+ ProjectionMonoid A × ProjectionMonoid B where
  toFun z := (map (fstStarRingHom (A := A) (B := B)) z, map (sndStarRingHom (A := A) (B := B)) z)
  invFun xy := map (inlStarRingHom (A := A) (B := B)) xy.1 +
    map (inrStarRingHom (A := A) (B := B)) xy.2
  left_inv z := ind (fun P ↦ by
    simp only [map_mk]
    let p₁ : Matrix (Fin P.size) (Fin P.size) (A × B) :=
      (P.proj.map (fstStarRingHom (A := A) (B := B))).map (inlStarRingHom (A := A) (B := B))
    let p₂ : Matrix (Fin P.size) (Fin P.size) (A × B) :=
      (P.proj.map (sndStarRingHom (A := A) (B := B))).map (inrStarRingHom (A := A) (B := B))
    have hp₁ : IsStarProjection p₁ := MatrixProjection.isStarProjection_map_matrix _
      (MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)
    have hp₂ : IsStarProjection p₂ := MatrixProjection.isStarProjection_map_matrix _
      (MatrixProjection.isStarProjection_map_matrix _ P.isStarProjection)
    have hmul : p₁ * p₂ = 0 := Matrix.ext fun i j ↦ by
      rw [Matrix.mul_apply, Matrix.zero_apply]; exact Finset.sum_eq_zero fun k _ ↦ by simp [p₁, p₂]
    have hsum : p₁ + p₂ = P.proj := Matrix.ext fun i j ↦ by simp [p₁, p₂]
    change ofProj p₁ hp₁ + ofProj p₂ hp₂ = mk P
    rw [← ofProj_add_of_mul_eq_zero hp₁ hp₂ hmul, ofProj_def]
    exact congrArg mk ((MatrixProjection.mk_eq_mk_iff.mpr hsum).trans (MatrixProjection.mk_proj P)))
    z
  right_inv := fun ⟨x, y⟩ ↦ by
    have hy0 : map (0 : B →⋆ₙ+* A) y = 0 :=
      ind (fun _ ↦ by rw [map_mk, mk_eq_zero_iff]; exact Matrix.ext fun _ _ ↦ rfl) y
    have hx0 : map (0 : A →⋆ₙ+* B) x = 0 :=
      ind (fun _ ↦ by rw [map_mk, mk_eq_zero_iff]; exact Matrix.ext fun _ _ ↦ rfl) x
    have h11 : fstStarRingHom.comp (inlStarRingHom (A := A) (B := B)) = .id A := by ext; rfl
    have h12 : fstStarRingHom.comp (inrStarRingHom (A := A) (B := B)) = 0 := by ext; rfl
    have h21 : sndStarRingHom.comp (inlStarRingHom (A := A) (B := B)) = 0 := by ext; rfl
    have h22 : sndStarRingHom.comp (inrStarRingHom (A := A) (B := B)) = .id B := by ext; rfl
    refine Prod.ext ?_ ?_ <;> dsimp <;>
      rw [map_add, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← map_comp, ← map_comp]
    · rw [h11, h12, map_id, AddMonoidHom.id_apply, hy0, add_zero]
    · rw [h21, h22, map_id, AddMonoidHom.id_apply, hx0, zero_add]
  map_add' z₁ z₂ := Prod.ext (map_add _ z₁ z₂) (map_add _ z₁ z₂)

/-- Forward evaluation formula for `ProjectionMonoid.prodAddEquiv`. -/
@[simp, grind =] lemma prodAddEquiv_apply (z : ProjectionMonoid (A × B)) :
    prodAddEquiv z =
      (map (fstStarRingHom (A := A) (B := B)) z, map (sndStarRingHom (A := A) (B := B)) z) := rfl

/-- Inverse evaluation formula for `ProjectionMonoid.prodAddEquiv`. -/
@[simp, grind =] lemma prodAddEquiv_symm_apply (xy : ProjectionMonoid A × ProjectionMonoid B) :
    prodAddEquiv.symm xy =
      map (inlStarRingHom (A := A) (B := B)) xy.1 +
        map (inrStarRingHom (A := A) (B := B)) xy.2 := rfl

end NonUnitalSemiring

/-! ### Unital Scale, Distinguished Unit Class, and Inner Unitary Invariance -/

section Unital
variable {A B : Type*} [Semiring A] [StarRing A] [Semiring B] [StarRing B]
/-- Embedding $[p] \coloneqq [1, \mathrm{diag}(p)] \in \mathcal{V}(A)$ of $p \in \mathcal{P}(A)$. -/
def ofLevelOne (p : A) (hp : IsStarProjection p) : ProjectionMonoid A :=
  mk (MatrixProjection.ofLevelOne p hp)

/-- Definitional equation for `ProjectionMonoid.ofLevelOne`. -/
lemma ofLevelOne_def (p : A) (hp : IsStarProjection p) :
    ofLevelOne p hp = mk (MatrixProjection.ofLevelOne p hp) := rfl

/-- Evaluating `ProjectionMonoid.mk` on `MatrixProjection.ofLevelOne p hp` yields
`ofLevelOne p hp`. -/
@[simp] lemma mk_ofLevelOne (p : A) (hp : IsStarProjection p) :
    mk (MatrixProjection.ofLevelOne p hp) = ofLevelOne p hp := rfl

/-- The level-$1$ class of $0 \in A$ vanishes in `ProjectionMonoid A`. -/
@[simp] lemma ofLevelOne_zero : ofLevelOne (0 : A) (.zero A) = 0 := by
  rw [ofLevelOne_def, mk_eq_zero_iff]; ext; rfl

variable (A) in
/-- Scale $\Sigma_{\mathcal{V}}(A) = \{[1, \mathrm{diag}(p)] : p \in \mathcal{P}(A)\}$ of a unital
$*$-semiring $A$. -/
def scale : Set (ProjectionMonoid A) :=
  {x : ProjectionMonoid A | ∃ (p : A) (hp : IsStarProjection p), ofLevelOne p hp = x}

variable (A) in
/-- Definitional equation for `ProjectionMonoid.scale`. -/
lemma scale_def :
    scale A = {x : ProjectionMonoid A | ∃ (p : A) (hp : IsStarProjection p), ofLevelOne p hp = x} :=
  rfl

/-- Membership characterization for the scale `ProjectionMonoid.scale A`. -/
@[grind =] lemma mem_scale_iff {x : ProjectionMonoid A} :
    x ∈ scale A ↔ ∃ (p : A) (hp : IsStarProjection p), ofLevelOne p hp = x := Iff.rfl

/-- Every level-$1$ projection class lies in `ProjectionMonoid.scale A`. -/
lemma ofLevelOne_mem_scale (p : A) (hp : IsStarProjection p) : ofLevelOne p hp ∈ scale A :=
  ⟨p, hp, rfl⟩

/-- The zero class lies in `ProjectionMonoid.scale A`. -/
@[simp] lemma zero_mem_scale : (0 : ProjectionMonoid A) ∈ scale A := ⟨0, .zero A, ofLevelOne_zero⟩

variable (A) in
/-- Distinguished unit class $u_{\mathcal{V}}(A) \coloneqq [1, \mathrm{diag}(1_A)] \in
\mathcal{V}(A)$. -/
def unitClass : ProjectionMonoid A := ofProj (1 : Matrix (Fin 1) (Fin 1) A) (.one _)

variable (A) in
/-- Definitional equation for `ProjectionMonoid.unitClass`. -/
lemma unitClass_def : unitClass A = ofProj (1 : Matrix (Fin 1) (Fin 1) A) (.one _) := rfl

/-- The unit class `unitClass A` equals the level-$1$ class of $1_A$. -/
lemma unitClass_eq_ofLevelOne_one : unitClass A = ofLevelOne (1 : A) (.one A) := by
  rw [unitClass_def, ofLevelOne_def, ofProj_def]
  refine congrArg mk (MatrixProjection.mk_eq_mk_iff.mpr ?_)
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

/-- The quotient class of `MatrixProjection.unit A` is `unitClass A`. -/
@[simp] lemma mk_unit : mk (MatrixProjection.unit A) = unitClass A :=
  (unitClass_eq_ofLevelOne_one (A := A)).symm

/-- The distinguished unit class `unitClass A` belongs to `ProjectionMonoid.scale A`. -/
@[simp] lemma unitClass_mem_scale : unitClass A ∈ scale A :=
  unitClass_eq_ofLevelOne_one (A := A) ▸ ofLevelOne_mem_scale (1 : A) (.one A)

/-- Unital $*$-homomorphisms preserve $u_{\mathcal{V}}(A)$. -/
@[simp] lemma map_unitClass {F : Type*} [FunLike F A B] [RingHomClass F A B] [StarHomClass F A B]
    (φ : F) : map φ (unitClass A) = unitClass B := by
  rw [unitClass_def, unitClass_def, map_ofProj]
  have heq : (1 : Matrix (Fin 1) (Fin 1) A).map φ = (1 : Matrix (Fin 1) (Fin 1) B) := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp
  exact ofProj_eq_ofProj_iff.mpr ((MatrixProjection.mk_eq_mk_iff.mpr heq) ▸ StablyEquiv.refl _)

/-- The $n \times n$ identity matrix projection satisfies $[n, I_n] = n \cdot u_{\mathcal{V}}(A)$
in $\mathcal{V}(A)$ for every $n \in \mathbb{N}$. -/
@[simp] theorem ofProj_one (n : ℕ) :
    ofProj (1 : Matrix (Fin n) (Fin n) A) (.one _) = n • unitClass A := by
  induction n with
  | zero =>
    have h0 : (1 : Matrix (Fin 0) (Fin 0) A) = 0 := Matrix.ext fun i _ ↦ i.elim0
    simp [h0]
  | succ n ih =>
    rw [succ_nsmul, ← ih, unitClass_def]
    have hblock : Matrix.finBlockDiag (1 : Matrix (Fin n) (Fin n) A)
        (1 : Matrix (Fin 1) (Fin 1) A) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A) :=
      Matrix.ext fun i j ↦ Fin.addCases
        (fun i₁ ↦ Fin.addCases (fun j₁ ↦ by simp [Matrix.one_apply, Fin.ext_iff])
          (fun j₂ ↦ by simp [Matrix.one_apply, Fin.ext_iff]; omega) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ by simp [Matrix.one_apply, Fin.ext_iff]; omega)
          (fun j₂ ↦ by simp [Matrix.one_apply, Fin.ext_iff]) j) i
    change ofProj (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) A) (.one _) =
      mk ((MatrixProjection.mk (1 : Matrix (Fin n) (Fin n) A) (.one _)).blockSum
        (MatrixProjection.mk (1 : Matrix (Fin 1) (Fin 1) A) (.one _)))
    exact mk_eq_mk_iff.mpr ((MatrixProjection.mk_eq_mk_iff.mpr hblock.symm) ▸ StablyEquiv.refl _)

/-- Inner unitary triviality: conjugation $x \mapsto u x u^*$ ($u \in \mathcal{U}(A)$) induces the
identity on $\mathcal{V}(A)$. -/
theorem map_innerUnitary_eq_id {F : Type*} [FunLike F A A] [NonUnitalRingHomClass F A A]
    [StarHomClass F A A] (u : unitary A) (φ : F)
    (hφ : ∀ x : A, φ x = (u : A) * x * star (u : A)) :
    map φ = AddMonoidHom.id (ProjectionMonoid A) := by
  ext x; refine ind (fun P ↦ ?_) x
  simp only [map_mk, AddMonoidHom.id_apply, mk_eq_mk_iff]
  let U : Matrix (Fin P.size) (Fin P.size) A := Matrix.diagonal fun _ ↦ (u : A)
  have hU_star : Uᴴ = Matrix.diagonal fun _ ↦ star (u : A) :=
    Matrix.diagonal_conjTranspose (fun _ : Fin P.size ↦ (u : A))
  have hU_left : Uᴴ * U = 1 := by
    rw [hU_star, Matrix.diagonal_mul_diagonal]; simp [Unitary.coe_star_mul_self u]
  have hmap : P.proj.map φ = U * P.proj * Uᴴ := by
    ext i j; rw [hU_star, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, hφ]
  refine ⟨P.proj * Uᴴ, ?_, ?_⟩
  · change (P.proj * Uᴴ)ᴴ * (P.proj * Uᴴ) = P.proj.map φ
    calc (P.proj * Uᴴ)ᴴ * (P.proj * Uᴴ) = U * (P.proj * P.proj) * Uᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            P.conjTranspose_proj, Matrix.mul_assoc]
      _ = P.proj.map φ := by rw [P.proj_mul_proj, hmap]
  · change (P.proj * Uᴴ) * (P.proj * Uᴴ)ᴴ = P.proj
    calc (P.proj * Uᴴ) * (P.proj * Uᴴ)ᴴ = P.proj * ((Uᴴ * U) * P.proj) := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            P.conjTranspose_proj, Matrix.mul_assoc]
      _ = P.proj := by rw [hU_left, Matrix.one_mul, P.proj_mul_proj]

/-- Inner unitary triviality for `Unitary.conjStarAlgAut`:
$\mathcal{V}(\mathrm{Ad}_u) = \mathrm{id}_{\mathcal{V}(A)}$. -/
@[simp] theorem map_conjStarAlgAut {S : Type*} [SMul S A] [IsScalarTower S A A]
    [SMulCommClass S A A] (u : unitary A) :
    map (Unitary.conjStarAlgAut S A u) = AddMonoidHom.id (ProjectionMonoid A) :=
  map_innerUnitary_eq_id u (Unitary.conjStarAlgAut S A u) (Unitary.conjStarAlgAut_apply u)

/-- Inner unitary conjugation induces `AddEquiv.refl` via `ProjectionMonoid.congrStarAlgEquiv`. -/
@[simp] lemma congrStarAlgEquiv_conjStarAlgAut {S : Type*} [Monoid S] [DistribMulAction S A]
    [IsScalarTower S A A] [SMulCommClass S A A] (u : unitary A) :
    congrStarAlgEquiv (Unitary.conjStarAlgAut S A u) = AddEquiv.refl (ProjectionMonoid A) := by
  ext x; simp

end Unital
end ProjectionMonoid

/-! ### Trace Invariance and Non-Vacuity / Degeneration Witnesses -/

section TraceAndWitnesses

/-- Over a non-unital commutative $*$-semiring, $P \sim_{\mathrm{st}} Q$ implies
$\mathrm{Tr}(p) = \mathrm{Tr}(q)$. -/
theorem StablyEquiv.trace_eq {R : Type*} [NonUnitalCommSemiring R] [StarRing R]
    {P Q : MatrixProjection R} (h : StablyEquiv P Q) : P.proj.trace = Q.proj.trace := by
  rcases h with ⟨V, hVP, hVQ⟩; rw [← hVP, ← hVQ, Matrix.trace_mul_comm]

namespace ProjectionMonoid

/-- Canonical additive monoid trace homomorphism $\mathrm{Tr} : \mathcal{V}(R) \to R$ over any
non-unital commutative $*$-semiring $R$. -/
def traceHom (R : Type*) [NonUnitalCommSemiring R] [StarRing R] : ProjectionMonoid R →+ R where
  toFun := Quotient.lift (fun P : MatrixProjection R ↦ P.proj.trace)
    fun _ _ h ↦ StablyEquiv.trace_eq h
  map_zero' := Matrix.trace_zero (Fin 0) R
  map_add' x y := Quotient.inductionOn₂ x y fun P Q ↦ by
    change (Matrix.finBlockDiag P.proj Q.proj).trace = P.proj.trace + Q.proj.trace
    rw [Matrix.trace, Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ Matrix.finBlockDiag_castAdd_castAdd P.proj Q.proj i i
    · exact Finset.sum_congr rfl fun j _ ↦ Matrix.finBlockDiag_natAdd_natAdd P.proj Q.proj j j

/-- Definitional equation for `ProjectionMonoid.traceHom`. -/
lemma traceHom_def (R : Type*) [NonUnitalCommSemiring R] [StarRing R] (x : ProjectionMonoid R) :
    traceHom R x = Quotient.lift (fun P : MatrixProjection R ↦ P.proj.trace)
      (fun _ _ h ↦ StablyEquiv.trace_eq h) x := rfl

/-- Evaluation of `ProjectionMonoid.traceHom` on a quotient class `mk P`. -/
@[simp, grind =] lemma traceHom_mk {R : Type*} [NonUnitalCommSemiring R] [StarRing R]
    (P : MatrixProjection R) : traceHom R (mk P) = P.proj.trace := rfl

/-- Evaluation of `ProjectionMonoid.traceHom` on a matrix projection class `ofProj p hp`. -/
@[simp, grind =] lemma traceHom_ofProj {R : Type*} [NonUnitalCommSemiring R] [StarRing R] {n : ℕ}
    (p : Matrix (Fin n) (Fin n) R) (hp : IsStarProjection p) :
    traceHom R (ofProj p hp) = p.trace := rfl

/-- The trace of the distinguished unit class `unitClass R` equals $1$. -/
@[simp] lemma traceHom_unitClass {R : Type*} [CommSemiring R] [StarRing R] :
    traceHom R (unitClass R) = 1 := by
  rw [unitClass_def, traceHom_ofProj, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]

/-- Over any nontrivial commutative $*$-semiring $R$, the distinguished unit class
$u_{\mathcal{V}}(R)$ is nonzero in $\mathcal{V}(R)$. -/
theorem unitClass_ne_zero_of_nontrivial_commSemiring (R : Type*) [CommSemiring R] [StarRing R]
    [Nontrivial R] : unitClass R ≠ 0 := by
  intro h; have htr : traceHom R (unitClass R) = traceHom R 0 := congrArg (traceHom R) h
  simp at htr

/-- Over any nontrivial commutative $*$-semiring $R$, $\mathcal{V}(R)$ is nontrivial. -/
instance instNontrivialOfCommSemiring (R : Type*) [CommSemiring R] [StarRing R] [Nontrivial R] :
    Nontrivial (ProjectionMonoid R) :=
  ⟨unitClass R, 0, unitClass_ne_zero_of_nontrivial_commSemiring R⟩

/-- Positive `[Nontrivial]` witness on $\mathcal{V}(\mathbb{C})$. -/
scoped instance instNontrivialComplex : Nontrivial (ProjectionMonoid ℂ) := inferInstance

/-- The distinguished unit class in $\mathcal{V}(\mathbb{C})$ is nonzero. -/
theorem unitClass_complex_ne_zero : unitClass ℂ ≠ 0 :=
  unitClass_ne_zero_of_nontrivial_commSemiring ℂ

/-- `[Nontrivial]` separation witness for `StablyEquiv` and `¬ StablyEquiv` over $\mathbb{C}$. -/
theorem exists_stablyEquiv_and_not_stablyEquiv_complex :
    (∃ P Q : MatrixProjection ℂ, P.size ≠ Q.size ∧ StablyEquiv P Q) ∧
      (∃ P Q : MatrixProjection ℂ, ¬ StablyEquiv P Q) :=
  ⟨⟨MatrixProjection.unit ℂ, (MatrixProjection.unit ℂ).pad 1, by simp, stablyEquiv_pad _ 1⟩,
   ⟨MatrixProjection.unit ℂ, .zero,
    fun h ↦ unitClass_complex_ne_zero (by rw [← mk_unit, ← mk_zero]; exact mk_eq_mk_iff.mpr h)⟩⟩

end ProjectionMonoid
end TraceAndWitnesses

end StarProjection

namespace Int

open StarProjection

/-- Every matrix $*$-projection over $2\mathbb{Z}$ (`Int.evenStarSubalgebra`) is zero, since
$\sum_k (P_{ki})^2 = P_{ii}$ and $(2m)^2 \ge 2(2m)$ with equality iff $m = 0$. -/
theorem eq_zero_of_isStarProjection_matrix_evenStarSubalgebra {n : ℕ}
    {p : Matrix (Fin n) (Fin n) evenStarSubalgebra} (hp : IsStarProjection p) : p = 0 := by
  have hcol : ∀ i : Fin n, ∑ k : Fin n, (p k i : ℤ) * (p k i : ℤ) = (p i i : ℤ) := fun i ↦ by
    have hmul : pᴴ * p = p := by
      rw [← Matrix.star_eq_conjTranspose, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
    simpa [Matrix.mul_apply] using congrArg Subtype.val (congrFun (congrFun hmul i) i)
  have hdiag : ∀ i : Fin n, (p i i : ℤ) = 0 := fun i ↦ by
    obtain ⟨m, hm⟩ := (p i i).property
    have hsq_le : (p i i : ℤ) * (p i i : ℤ) ≤ ∑ k : Fin n, (p k i : ℤ) * (p k i : ℤ) :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (p k i : ℤ)) (Finset.mem_univ i)
    rw [hcol i, ← hm] at hsq_le
    have hm0 : m = 0 := by nlinarith
    omega
  refine Matrix.ext fun k i ↦ Subtype.ext ?_
  change (p k i : ℤ) = 0
  have hnonneg : (p k i : ℤ) * (p k i : ℤ) ≤ 0 :=
    (Finset.single_le_sum (fun l _ ↦ mul_self_nonneg (p l i : ℤ)) (Finset.mem_univ k)).trans_eq
      (by rw [hcol i, hdiag i])
  exact mul_self_eq_zero.mp (le_antisymm hnonneg (mul_self_nonneg _))

/-- Degeneration witness: $\mathcal{V}(2\mathbb{Z})$ is a `Subsingleton` despite
`Nontrivial Int.evenStarSubalgebra`. -/
scoped instance instSubsingletonProjectionMonoidEvenStarSubalgebra :
    Subsingleton (ProjectionMonoid evenStarSubalgebra) :=
  ⟨fun x y ↦ ProjectionMonoid.ind (fun P ↦ ProjectionMonoid.ind (fun Q ↦ by
    have hP : ProjectionMonoid.mk P = 0 := ProjectionMonoid.mk_eq_zero_iff.mpr
      (eq_zero_of_isStarProjection_matrix_evenStarSubalgebra P.isStarProjection)
    have hQ : ProjectionMonoid.mk Q = 0 := ProjectionMonoid.mk_eq_zero_iff.mpr
      (eq_zero_of_isStarProjection_matrix_evenStarSubalgebra Q.isStarProjection)
    rw [hP, hQ]) y) x⟩

end Int
