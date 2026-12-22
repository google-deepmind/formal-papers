module

public import PaperLib.AlgebraicGeometry.Picard.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Hom
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Relative
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Splitting

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Ample Line Bundles: Tensor Closure, Pullback, and Projective-Line Witnesses

An isomorphism class `a ∈ Pic(X)` on a scheme `X` is ample (`LineBundleClass.IsAmple`) if `X` is
quasi-compact and covered by affine nonvanishing loci `X_s` of global sections of positive powers
`aⁿ`. This module establishes permanence properties of ample line-bundle classes on arbitrary
schemes together with sharp positive and negative witnesses on the projective line `ℙ¹_K`:

* every global-section nonvanishing locus `X_s` of an invertible sheaf is retrocompact, so any
  scheme carrying an ample line-bundle class is quasi-separated;
* on a quasi-compact quasi-separated scheme, local sections `t ∈ Γ(M, X_s)` extend to global
  sections `u ∈ Γ(L^{⊗ k} ⊗ M, ⊤)` (`k ≥ 1`) with `u|_{X_s} = s|_{X_s}^{⊗ k} ⊗ t` and `X_u = X_t`,
  making the affine nonvanishing loci of positive powers of an ample class a topological basis;
* twisting any invertible sheaf `F` by `aⁿ` for sufficiently large `n ≥ N` covers `X` by affine
  nonvanishing loci and yields global generation;
* ampleness is closed under tensoring with globally generated invertible sheaves, positive powers
  (`(aⁿ).IsAmple ↔ a.IsAmple` for `n > 0`), multiplication in `Pic(X)`, pullback along affine
  morphisms (including closed immersions and finite morphisms), and pullback along open immersions
  and general immersions from quasi-compact sources;
* on `ℙ¹_K` over any field `K`, `[𝒪(d)]` is ample if and only if `d > 0`; hence `Pic(ℙ¹_K)` is
  nontrivial, and `[𝒪(1)]` and `[𝒪]` on `ℙ¹_ℚ` witness satisfiability and non-triviality.

## Main declarations

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.IsAmple`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.npow`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.npowSection`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPowLeft`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPowLeftSection`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.mulPowSection`: ampleness predicate and concrete
  iterated tensor powers.
* `AlgebraicGeometry.Scheme.Modules.isRetrocompact_nonvanishingLocus`,
  `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_mem_nonvanishingLocus_le`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isBasis_affine_nonvanishingLocus`:
  retrocompactness, section extension, and the affine nonvanishing neighborhood basis.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_forall_ge_isGloballyGenerated`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.mul_of_isGloballyGenerated`: asymptotic global
  generation and globally generated twist closure.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback_of_isAffineHom`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback_of_isOpenImmersion`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback_of_isImmersion`: pullback stability.
* `TauCeti.AlgebraicGeometry.projectiveLine.isAmple_twistingSheaf_iff`,
  `TauCeti.AlgebraicGeometry.projectiveLine.not_isQuasiAffine`,
  `TauCeti.AlgebraicGeometry.projectiveLine.instNontrivialLineBundleClass`: twisting-sheaf
  characterization and nontriviality of `Pic(ℙ¹_K)`.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace MonoidalCategory

universe u

/-! ### Ampleness on invertible sheaves and iterated tensor powers -/

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry

section TensorPowers

variable {X : Scheme.{u}}

/-- An invertible sheaf `L` on `X` is **ample** if its isomorphism class `[L] ∈ Pic(X)` is ample. -/
def IsAmple (L : InvertibleSheaf X) : Prop := (LineBundleClass.mk L).IsAmple

/-- Equality unfolding `InvertibleSheaf.IsAmple` to `LineBundleClass.IsAmple`. -/
theorem isAmple_def (L : InvertibleSheaf X) : L.IsAmple = (LineBundleClass.mk L).IsAmple := by rfl

/-- An invertible sheaf `L` is ample if and only if its Picard class `[L]` is ample. -/
@[simp, grind =]
theorem isAmple_iff {L : InvertibleSheaf X} : L.IsAmple ↔ (LineBundleClass.mk L).IsAmple := Iff.rfl

/-- Ampleness of invertible sheaves is invariant under isomorphism of underlying `𝒪_X`-modules. -/
theorem isAmple_iff_of_iso {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj) :
    L.IsAmple ↔ K.IsAmple := by
  rw [isAmple_iff, isAmple_iff, LineBundleClass.mk_eq_mk_iff.mpr ⟨e⟩]

/-- Concrete `k`-fold tensor power `L^{⊗ k}` of an invertible sheaf `L`, with `L^{⊗ 0}` equal to
`InvertibleSheaf.trivial X` and `L^{⊗ (k + 1)} = L^{⊗ k} ⊗ L`. -/
@[expose]
noncomputable def npow (L : InvertibleSheaf X) : ℕ → InvertibleSheaf X
  | 0 => InvertibleSheaf.trivial X
  | k + 1 => InvertibleSheaf.tensorProduct (npow L k) L

/-- Recursion equation expressing `npow L k` via `Nat.rec`. -/
theorem npow_def (L : InvertibleSheaf X) (k : ℕ) :
    npow L k = Nat.rec (InvertibleSheaf.trivial X)
      (fun _ ih ↦ InvertibleSheaf.tensorProduct ih L) k := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (fun M ↦ InvertibleSheaf.tensorProduct M L) ih

-- Keep `:= by rfl` (not `:= rfl`) so `simp` does not mark `npow_zero`/`npow_succ` as syntactic
-- `rfl`-theorems that rewrite inside dependent morphism types (e.g. `TangentPositivity`).
/-- The `0`-th tensor power `npow L 0` is the trivial invertible sheaf. -/
@[simp, grind =]
theorem npow_zero (L : InvertibleSheaf X) : npow L 0 = InvertibleSheaf.trivial X := by rfl

/-- The `(k + 1)`-st tensor power `npow L (k + 1)` is `(npow L k) ⊗ L`. -/
@[simp, grind =]
theorem npow_succ (L : InvertibleSheaf X) (k : ℕ) :
    npow L (k + 1) = InvertibleSheaf.tensorProduct (npow L k) L := by rfl

/-- The Picard class of `npow L k` is `(mk L) ^ k`. -/
@[simp, grind =]
theorem mk_npow (L : InvertibleSheaf X) (k : ℕ) :
    LineBundleClass.mk (npow L k) = LineBundleClass.mk L ^ k := by
  induction k with
  | zero => rw [npow_zero, LineBundleClass.mk_trivial, pow_zero]
  | succ k ih => rw [npow_succ, LineBundleClass.mk_tensorProduct, ih, pow_succ]

/-- The `k`-th tensor-power section `s^{⊗ k} ∈ Γ((npow L k).obj, U)` of `s ∈ Γ(L.obj, U)`. -/
noncomputable def npowSection (L : InvertibleSheaf X) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ((npow L k).obj, U)
  | 0, U, _ => (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U))
  | k + 1, U, s => tmulSection (npow L k) L U (npowSection L k U s) s

/-- Recursion equation expressing `npowSection L k U s` via `Nat.rec`. -/
theorem npowSection_def (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) :
    npowSection L k U s =
      Nat.rec (motive := fun k ↦ Γ((npow L k).obj, U))
        ((InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)))
        (fun k ih ↦ tmulSection (npow L k) L U ih s) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun t ↦ tmulSection (npow L k) L U t s) ih

/-- The `0`-th tensor-power section is the image of `1 ∈ Γ(X, U)` in the trivial sheaf. -/
@[simp, grind =]
theorem npowSection_zero (L : InvertibleSheaf X) (U : X.Opens) (s : Γ(L.obj, U)) :
    npowSection L 0 U s = (InvertibleSheaf.trivialObjIsoUnit X).inv.app U (1 : Γ(X, U)) := by rfl

/-- The `(k + 1)`-st tensor-power section is the pure tensor `s^{⊗ k} ⊗ s`. -/
@[simp, grind =]
theorem npowSection_succ (L : InvertibleSheaf X) (k : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) :
    npowSection L (k + 1) U s = tmulSection (npow L k) L U (npowSection L k U s) s := by rfl

/-- The nonvanishing locus of the `0`-th tensor-power section `s^{⊗ 0}` over `U` is all of `U`. -/
theorem nonvanishingLocus_npowSection_zero (L : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) : (npow L 0).obj.nonvanishingLocus (npowSection L 0 U s) = U :=
  (Scheme.Modules.nonvanishingLocus_hom_app
    (InvertibleSheaf.trivialObjIsoUnit X).symm (1 : Γ(X, U))).trans
    ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(X, U))).trans X.basicOpen_one)

/-- For every positive exponent `k > 0`, the nonvanishing locus of `s^{⊗ k}` equals `X_s`. -/
theorem nonvanishingLocus_npowSection_of_pos (L : InvertibleSheaf X) {k : ℕ} (hk : 0 < k)
    (U : X.Opens) (s : Γ(L.obj, U)) :
    (npow L k).obj.nonvanishingLocus (npowSection L k U s) = L.obj.nonvanishingLocus s := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    change (InvertibleSheaf.tensorProduct (npow L k) L).obj.nonvanishingLocus
      (tmulSection (npow L k) L U (npowSection L k U s) s) = L.obj.nonvanishingLocus s
    rw [nonvanishingLocus_tmulSection]
    rcases k.eq_zero_or_pos with rfl | hk'
    · rw [nonvanishingLocus_npowSection_zero]
      exact inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le s)
    · rw [ih hk', inf_idem]

/-- `npowSection` commutes with restriction along inclusions of open subsets. -/
@[simp, grind =]
theorem map_npowSection (L : InvertibleSheaf X) (k : ℕ) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(L.obj, U)) :
    (npow L k).obj.presheaf.map j.op (npowSection L k U s) =
      npowSection L k V (L.obj.presheaf.map j.op s) := by
  induction k with
  | zero =>
    exact ((InvertibleSheaf.trivialObjIsoUnit X).inv.mapPresheaf.naturality_apply j.op
      (1 : Γ(X, U))).symm.trans (congrArg ((InvertibleSheaf.trivialObjIsoUnit X).inv.app V)
      (map_one (X.presheaf.map j.op).hom))
  | succ k ih =>
    change (InvertibleSheaf.tensorProduct (npow L k) L).obj.presheaf.map j.op
      (tmulSection (npow L k) L U (npowSection L k U s) s) =
      tmulSection (npow L k) L V (npowSection L k V (L.obj.presheaf.map j.op s))
        (L.obj.presheaf.map j.op s)
    rw [map_tmulSection, ih]

/-- Concrete iterated left tensoring `L^{⊗ k} ⊗ M`, defined recursively so that
`tensorPowLeft L M (m + d)` extends `tensorPowLeft L M m` by `d` outer `L`-factors with
definitional equality `m + (d + 1) = (m + d) + 1`. -/
@[expose]
noncomputable def tensorPowLeft (L M : InvertibleSheaf X) : ℕ → InvertibleSheaf X
  | 0 => M
  | k + 1 => InvertibleSheaf.tensorProduct L (tensorPowLeft L M k)

/-- Recursion equation expressing `tensorPowLeft L M k` via `Nat.rec`. -/
theorem tensorPowLeft_def (L M : InvertibleSheaf X) (k : ℕ) :
    tensorPowLeft L M k = Nat.rec M (fun _ ih ↦ InvertibleSheaf.tensorProduct L ih) k := by
  induction k with
  | zero => rfl
  | succ _ ih => exact congrArg (InvertibleSheaf.tensorProduct L) ih

-- Keep `:= by rfl` (not `:= rfl`) so `simp` does not rewrite inside dependent morphism types.
/-- Left tensoring `M` by `0` copies of `L` is `M`. -/
@[simp, grind =]
theorem tensorPowLeft_zero (L M : InvertibleSheaf X) : tensorPowLeft L M 0 = M := by rfl

/-- Left tensoring `M` by `k + 1` copies of `L` is `L ⊗ (L^{⊗ k} ⊗ M)`. -/
@[simp, grind =]
theorem tensorPowLeft_succ (L M : InvertibleSheaf X) (k : ℕ) :
    tensorPowLeft L M (k + 1) = InvertibleSheaf.tensorProduct L (tensorPowLeft L M k) := by rfl

/-- The Picard class of `tensorPowLeft L M k` is `(mk L) ^ k * mk M`. -/
@[simp, grind =]
theorem mk_tensorPowLeft (L M : InvertibleSheaf X) (k : ℕ) :
    LineBundleClass.mk (tensorPowLeft L M k) = LineBundleClass.mk L ^ k * LineBundleClass.mk M := by
  induction k with
  | zero => rw [tensorPowLeft_zero, pow_zero, one_mul]
  | succ k ih => rw [tensorPowLeft_succ, LineBundleClass.mk_tensorProduct, ih, pow_succ', mul_assoc]

/-- The pure-tensor section `s^{⊗ k} ⊗ t ∈ Γ((tensorPowLeft L M k).obj, U)`. -/
noncomputable def tensorPowLeftSection (L M : InvertibleSheaf X) :
    (k : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ(M.obj, U) → Γ((tensorPowLeft L M k).obj, U)
  | 0, _, _, t => t
  | k + 1, U, s, t => tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s t)

/-- Recursion equation expressing `tensorPowLeftSection L M k U s t` via `Nat.rec`. -/
theorem tensorPowLeftSection_def (L M : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    tensorPowLeftSection L M k U s t =
      Nat.rec (motive := fun k ↦ Γ((tensorPowLeft L M k).obj, U))
        t (fun k ih ↦ tmulSection L (tensorPowLeft L M k) U s ih) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (tmulSection L (tensorPowLeft L M k) U s) ih

/-- The `0`-th left tensor-power section `s^{⊗ 0} ⊗ t` is `t`. -/
@[simp, grind =]
theorem tensorPowLeftSection_zero (L M : InvertibleSheaf X) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) : tensorPowLeftSection L M 0 U s t = t := by rfl

/-- The `(k + 1)`-st left tensor-power section is `s ⊗ (s^{⊗ k} ⊗ t)`. -/
@[simp, grind =]
theorem tensorPowLeftSection_succ (L M : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    tensorPowLeftSection L M (k + 1) U s t =
      tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s t) := by rfl

/-- For `k ≥ 1`, the nonvanishing locus of `tensorPowLeftSection L M k U s t` is `X_s ⊓ X_t`. -/
theorem nonvanishingLocus_tensorPowLeftSection_of_pos (L M : InvertibleSheaf X) {k : ℕ}
    (hk : 0 < k) (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    (tensorPowLeft L M k).obj.nonvanishingLocus (tensorPowLeftSection L M k U s t) =
      L.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus t := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    change (InvertibleSheaf.tensorProduct L (tensorPowLeft L M k)).obj.nonvanishingLocus
      (tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s t)) =
      L.obj.nonvanishingLocus s ⊓ M.obj.nonvanishingLocus t
    rw [nonvanishingLocus_tmulSection]
    rcases k.eq_zero_or_pos with rfl | hk'
    · rfl
    · rw [ih hk', ← inf_assoc, inf_idem]

/-- `tensorPowLeftSection` commutes with restriction along inclusions of open subsets. -/
@[simp, grind =]
theorem map_tensorPowLeftSection (L M : InvertibleSheaf X) (k : ℕ) {U V : X.Opens} (j : V ⟶ U)
    (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    (tensorPowLeft L M k).obj.presheaf.map j.op (tensorPowLeftSection L M k U s t) =
      tensorPowLeftSection L M k V (L.obj.presheaf.map j.op s) (M.obj.presheaf.map j.op t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (InvertibleSheaf.tensorProduct L (tensorPowLeft L M k)).obj.presheaf.map j.op
      (tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s t)) =
      tmulSection L (tensorPowLeft L M k) V (L.obj.presheaf.map j.op s)
        (tensorPowLeftSection L M k V (L.obj.presheaf.map j.op s) (M.obj.presheaf.map j.op t))
    rw [map_tmulSection, ih]

/-- Scaling the left section `s` by `r ∈ Γ(X, U)` scales `s^{⊗ k} ⊗ t` by `r ^ k`. -/
theorem tensorPowLeftSection_smul_left (L M : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    tensorPowLeftSection L M k U (r • s) t = r ^ k • tensorPowLeftSection L M k U s t := by
  induction k with
  | zero => change (t : Γ(M.obj, U)) = r ^ 0 • t; rw [pow_zero, one_smul]
  | succ k ih =>
    change tmulSection L (tensorPowLeft L M k) U (r • s) (tensorPowLeftSection L M k U (r • s) t) =
      r ^ (k + 1) • tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s t)
    rw [ih, tmulSection_smul_left, tmulSection_smul_right, smul_smul, ← pow_succ']

/-- Scaling the right section `t` by `r ∈ Γ(X, U)` scales `s^{⊗ k} ⊗ t` by `r`. -/
theorem tensorPowLeftSection_smul_right (L M : InvertibleSheaf X) (k : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    tensorPowLeftSection L M k U s (r • t) = r • tensorPowLeftSection L M k U s t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s (r • t)) =
      r • tmulSection L (tensorPowLeft L M k) U s (tensorPowLeftSection L M k U s t)
    rw [ih, tmulSection_smul_right]

/-- Multiply a section `w` of `tensorPowLeft L M m` on the left by `d` factors of `s ∈ Γ(L.obj, U)`,
landing definitionally in `tensorPowLeft L M (m + d)`. -/
noncomputable def mulPowSection (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ} :
    (d : ℕ) → (U : X.Opens) → Γ(L.obj, U) → Γ((tensorPowLeft L M m).obj, U) →
      Γ((tensorPowLeft L M (m + d)).obj, U)
  | 0, _, _, w => w
  | d + 1, U, s, w => tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w)

/-- Recursion equation expressing `mulPowSection L d U s w` via `Nat.rec`. -/
theorem mulPowSection_def (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    mulPowSection L d U s w =
      Nat.rec (motive := fun d ↦ Γ((tensorPowLeft L M (m + d)).obj, U))
        w (fun d ih ↦ tmulSection L (tensorPowLeft L M (m + d)) U s ih) d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg (tmulSection L (tensorPowLeft L M (m + d)) U s) ih

/-- Multiplying a section `w` on the left by `0` factors of `s` returns `w`. -/
@[simp, grind =]
theorem mulPowSection_zero (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    mulPowSection L 0 U s w = w := by rfl

/-- Multiplying `w` on the left by `d + 1` factors of `s` is `s ⊗ mulPowSection L d U s w`. -/
@[simp, grind =]
theorem mulPowSection_succ (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    mulPowSection L (d + 1) U s w =
      tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w) := by rfl

private lemma map_mulPowSection (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (d : ℕ) {U V : X.Opens} (j : V ⟶ U) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    (tensorPowLeft L M (m + d)).obj.presheaf.map j.op (mulPowSection L d U s w) =
      mulPowSection L d V (L.obj.presheaf.map j.op s)
        ((tensorPowLeft L M m).obj.presheaf.map j.op w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (InvertibleSheaf.tensorProduct L (tensorPowLeft L M (m + d))).obj.presheaf.map j.op
      (tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w)) =
      tmulSection L (tensorPowLeft L M (m + d)) V (L.obj.presheaf.map j.op s)
        (mulPowSection L d V (L.obj.presheaf.map j.op s)
          ((tensorPowLeft L M m).obj.presheaf.map j.op w))
    rw [map_tmulSection, ih]

private lemma mulPowSection_sub (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w₁ w₂ : Γ((tensorPowLeft L M m).obj, U)) :
    mulPowSection L d U s (w₁ - w₂) = mulPowSection L d U s w₁ - mulPowSection L d U s w₂ := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s (w₁ - w₂)) =
      tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w₁) -
        tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w₂)
    rw [ih, tmulSection_sub_right]

private lemma mulPowSection_apply_zero (L M : InvertibleSheaf X) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) : mulPowSection L (M := M) (m := m) d U s 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s 0) =
      (0 : Γ((InvertibleSheaf.tensorProduct L (tensorPowLeft L M (m + d))).obj, U))
    rw [ih, tmulSection_zero_right]

private lemma mulPowSection_smul_right (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    mulPowSection L d U s (r • w) = r • mulPowSection L d U s w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s (r • w)) =
      r • tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w)
    rw [ih, tmulSection_smul_right]

private lemma mulPowSection_smul (L : InvertibleSheaf X) {M : InvertibleSheaf X} {m : ℕ}
    (d : ℕ) (U : X.Opens) (r : Γ(X, U)) (e : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    mulPowSection L d U (r • e) w = mulPowSection L d U e (r ^ d • w) := by
  induction d with
  | zero => change (w : Γ((tensorPowLeft L M m).obj, U)) = r ^ 0 • w; rw [pow_zero, one_smul]
  | succ d ih =>
    change tmulSection L (tensorPowLeft L M (m + d)) U (r • e) (mulPowSection L d U (r • e) w) =
      tmulSection L (tensorPowLeft L M (m + d)) U e (mulPowSection L d U e (r ^ (d + 1) • w))
    rw [tmulSection_smul_left, ih, ← tmulSection_smul_right, ← mulPowSection_smul_right,
      smul_smul, ← pow_succ']

private lemma mulPowSection_tensorPowLeftSection (L M : InvertibleSheaf X) (m d : ℕ)
    (U : X.Opens) (s : Γ(L.obj, U)) (t : Γ(M.obj, U)) :
    mulPowSection L d U s (tensorPowLeftSection L M m U s t) =
      tensorPowLeftSection L M (m + d) U s t := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change tmulSection L (tensorPowLeft L M (m + d)) U s
      (mulPowSection L d U s (tensorPowLeftSection L M m U s t)) =
      tmulSection L (tensorPowLeft L M (m + d)) U s (tensorPowLeftSection L M (m + d) U s t)
    rw [ih]

private lemma nonvanishingLocus_mulPowSection_le (L : InvertibleSheaf X) {M : InvertibleSheaf X}
    {m : ℕ} (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U)) :
    (tensorPowLeft L M (m + d)).obj.nonvanishingLocus (mulPowSection L d U s w) ≤
      (tensorPowLeft L M m).obj.nonvanishingLocus w := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    change (InvertibleSheaf.tensorProduct L (tensorPowLeft L M (m + d))).obj.nonvanishingLocus
      (tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w)) ≤
      (tensorPowLeft L M m).obj.nonvanishingLocus w
    rw [nonvanishingLocus_tmulSection]; exact inf_le_right.trans ih

private lemma nonvanishingLocus_mulPowSection_eq (L : InvertibleSheaf X) {M : InvertibleSheaf X}
    {m : ℕ} (d : ℕ) (U : X.Opens) (s : Γ(L.obj, U)) (w : Γ((tensorPowLeft L M m).obj, U))
    (hw : (tensorPowLeft L M m).obj.nonvanishingLocus w ≤ L.obj.nonvanishingLocus s) :
    (tensorPowLeft L M (m + d)).obj.nonvanishingLocus (mulPowSection L d U s w) =
      (tensorPowLeft L M m).obj.nonvanishingLocus w := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (InvertibleSheaf.tensorProduct L (tensorPowLeft L M (m + d))).obj.nonvanishingLocus
      (tmulSection L (tensorPowLeft L M (m + d)) U s (mulPowSection L d U s w)) =
      (tensorPowLeft L M m).obj.nonvanishingLocus w
    rw [nonvanishingLocus_tmulSection, ih]; exact inf_eq_right.mpr hw

end TensorPowers
end TauCeti.AlgebraicGeometry.InvertibleSheaf

/-! ### Retrocompactness, section extension, and the affine nonvanishing basis -/

namespace AlgebraicGeometry.Scheme.Modules

/-- Every nonvanishing locus `X_s` of a global section `s ∈ Γ(M, ⊤)` of an invertible `𝒪_X`-module
`M` is retrocompact in `X`: its intersection with any compact open subset is compact. -/
theorem isRetrocompact_nonvanishingLocus {X : Scheme.{u}} {M : X.Modules}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] (s : Γ(M, ⊤)) :
    IsRetrocompact (X := X) (M.nonvanishingLocus s) := by
  intro V hVc hVo
  let V₀ : X.Opens := ⟨V, hVo⟩
  have hcover (x : V₀) : ∃ W : X.affineOpens, (x : X) ∈ W.val ∧ W.val ≤ V₀ ∧
      ∃ (T : X.Opens) (_ : SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅ M.over T),
        W.val ≤ T := by
    obtain ⟨T, t, hxT⟩ := exists_mem_trivialization M x.val
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      (⟨x.property, hxT⟩ : (x : X) ∈ V₀ ⊓ T) (V₀ ⊓ T).isOpen
    have hWV' : W ≤ V₀ ⊓ T := hWV
    exact ⟨⟨W, hW⟩, hxW, hWV'.trans inf_le_left, T, t, hWV'.trans inf_le_right⟩
  choose W hxW hWV T tr hWT using hcover
  obtain ⟨F, hF⟩ := hVc.elim_finite_subcover (fun x : V₀ ↦ ((W x).val : Set X))
    (fun x ↦ (W x).val.isOpen) (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩)
  have hbasic (x : V₀) : IsCompact (((M.nonvanishingLocus s ⊓ (W x).val : X.Opens) : Set X)) := by
    have heq : M.nonvanishingLocus s ⊓ (W x).val = X.basicOpen (trivializationCoordinate M (tr x)
        (homOfLE (hWT x)) (M.presheaf.map (W x).val.leTop.op s)) := by
      rw [inf_comm, ← nonvanishingLocus_map,
        nonvanishingLocus_eq_basicOpen (tr x) (homOfLE (hWT x))]
    exact heq ▸ ((W x).property.basicOpen _).isCompact
  have hunion : (M.nonvanishingLocus s : Set X) ∩ V =
      ⋃ x ∈ F, (((M.nonvanishingLocus s ⊓ (W x).val : X.Opens) : Set X)) := by
    ext y; simp only [Opens.coe_inf, Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨hyS, hyV⟩ ↦ ?_, fun ⟨x, _, hyS, hyW⟩ ↦ ⟨hyS, hWV x hyW⟩⟩
    obtain ⟨x, hxF, hyW⟩ := Set.mem_iUnion₂.mp (hF hyV); exact ⟨x, hxF, hyS, hyW⟩
  exact hunion ▸ F.isCompact_biUnion fun x _ ↦ hbasic x

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace InvertibleSheaf

section SectionExtension

variable {X : Scheme.{u}}

private lemma exists_compatible_mulPowSection [QuasiSeparatedSpace X]
    {ι : Type*} [Finite ι] (W : ι → X.affineOpens)
    (L M : InvertibleSheaf X) (m : ℕ) (s : Γ(L.obj, ⊤))
    (e : ∀ i : ι, Γ(L.obj, (W i).val))
    (f : ∀ i : ι, Γ(X, (W i).val))
    (hsf : ∀ i : ι, L.obj.presheaf.map (W i).val.leTop.op s = f i • e i)
    (hbasic : ∀ i : ι, X.basicOpen (f i) = (W i).val ⊓ L.obj.nonvanishingLocus s)
    (w : ∀ i : ι, Γ((tensorPowLeft L M m).obj, (W i).val))
    (target₀ : Γ((tensorPowLeft L M m).obj, L.obj.nonvanishingLocus s))
    (hw_res : ∀ i : ι, (tensorPowLeft L M m).obj.presheaf.map
        (homOfLE (inf_le_left : (W i).val ⊓ L.obj.nonvanishingLocus s ≤ (W i).val)).op (w i) =
        (tensorPowLeft L M m).obj.presheaf.map
          (homOfLE (inf_le_right : (W i).val ⊓ L.obj.nonvanishingLocus s ≤
            L.obj.nonvanishingLocus s)).op target₀) :
    ∃ d : ℕ, TopCat.Presheaf.IsCompatible (tensorPowLeft L M (m + d)).obj.presheaf
      (fun i : ι ↦ (W i).val)
      (fun i : ι ↦ mulPowSection L d (W i).val (L.obj.presheaf.map (W i).val.leTop.op s)
          (w i)) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let Us : X.Opens := L.obj.nonvanishingLocus s
  have hoverlap (p : ι × ι) : ∃ d₀ : ℕ,
      X.presheaf.map (homOfLE (inf_le_left : (W p.1).val ⊓ (W p.2).val ≤ (W p.1).val)).op
          (f p.1) ^ d₀ •
        ((tensorPowLeft L M m).obj.presheaf.map (homOfLE inf_le_left).op (w p.1) -
          (tensorPowLeft L M m).obj.presheaf.map (homOfLE inf_le_right).op (w p.2)) = 0 := by
    let O : X.Opens := (W p.1).val ⊓ (W p.2).val
    have hOc : IsCompact (O : Set X) :=
      QuasiSeparatedSpace.inter_isCompact ((W p.1).val : Set X) ((W p.2).val : Set X)
        (W p.1).val.isOpen (W p.1).property.isCompact (W p.2).val.isOpen (W p.2).property.isCompact
    let fp := X.presheaf.map (homOfLE (inf_le_left : O ≤ (W p.1).val)).op (f p.1)
    refine (tensorPowLeft L M m).obj.exists_pow_smul_eq_zero_of_isCompact hOc fp _ ?_
    have hbo : X.basicOpen fp ≤ O ⊓ Us := by
      rw [X.basicOpen_res, hbasic p.1]; exact inf_le_inf_left O inf_le_right
    have h1 : X.basicOpen fp ≤ (W p.1).val ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_left)
    have h2 : X.basicOpen fp ≤ (W p.2).val ⊓ Us := hbo.trans (inf_le_inf_right Us inf_le_right)
    rw [Scheme.Modules.basicOpenRestrict_apply, map_sub, sub_eq_zero,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_left)
        (homOfLE h1 ≫ homOfLE inf_le_left),
      Subsingleton.elim (homOfLE (X.basicOpen_le fp) ≫ homOfLE inf_le_right)
        (homOfLE h2 ≫ homOfLE inf_le_left),
      op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
      hw_res p.1, hw_res p.2, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
  choose d₀ hd₀ using hoverlap
  let d : ℕ := Finset.univ.sup d₀
  refine ⟨d, fun i j ↦ ?_⟩
  let O : X.Opens := (W i).val ⊓ (W j).val
  have hkill : X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i).val)).op (f i) ^ d •
      ((tensorPowLeft L M m).obj.presheaf.map (homOfLE inf_le_left).op (w i) -
        (tensorPowLeft L M m).obj.presheaf.map (homOfLE inf_le_right).op (w j)) = 0 := by
    have hle : d₀ (i, j) ≤ d := Finset.le_sup (f := d₀) (Finset.mem_univ (i, j))
    rw [← Nat.sub_add_cancel hle, pow_add, mul_smul, hd₀ (i, j), smul_zero]
  have hsO : L.obj.presheaf.map O.leTop.op s =
      X.presheaf.map (homOfLE (inf_le_left : O ≤ (W i).val)).op (f i) •
        L.obj.presheaf.map (homOfLE (inf_le_left : O ≤ (W i).val)).op (e i) := by
    have htop : L.obj.presheaf.map O.leTop.op s = L.obj.presheaf.map
        (homOfLE (inf_le_left : O ≤ (W i).val)).op (L.obj.presheaf.map (W i).val.leTop.op s) := by
      rw [← Functor.map_comp_apply]; rfl
    rw [htop, hsf i, Scheme.Modules.map_smul]
  change (tensorPowLeft L M (m + d)).obj.presheaf.map (homOfLE (inf_le_left : O ≤ (W i).val)).op _ =
    (tensorPowLeft L M (m + d)).obj.presheaf.map (homOfLE (inf_le_right : O ≤ (W j).val)).op _
  rw [← sub_eq_zero, map_mulPowSection, map_mulPowSection,
    ← Functor.map_comp_apply L.obj.presheaf, ← Functor.map_comp_apply L.obj.presheaf,
    Subsingleton.elim ((W i).val.leTop.op ≫ (homOfLE (inf_le_left : O ≤ (W i).val)).op) O.leTop.op,
    Subsingleton.elim ((W j).val.leTop.op ≫ (homOfLE (inf_le_right : O ≤ (W j).val)).op) O.leTop.op,
    ← mulPowSection_sub, hsO, mulPowSection_smul, hkill, mulPowSection_apply_zero L M m d O _]

/-- **Section extension from `X_s` on a quasi-compact quasi-separated scheme.** Let `L` and `M` be
invertible sheaves on a quasi-compact quasi-separated scheme `X`, let `s ∈ Γ(L.obj, ⊤)` be a global
section, and let `t ∈ Γ(M.obj, X_s)` be a section over `X_s = L.obj.nonvanishingLocus s`. Then there
exist `k ≥ 1` and a global section `u ∈ Γ((tensorPowLeft L M k).obj, ⊤)` whose restriction to `X_s`
is `s|_{X_s}^{⊗ k} ⊗ t` and whose nonvanishing locus satisfies `X_u = M.obj.nonvanishingLocus t`. -/
theorem exists_tensorPowLeftSection_nonvanishingLocus_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L M : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (t : Γ(M.obj, L.obj.nonvanishingLocus s)) :
    ∃ (k : ℕ) (_ : 1 ≤ k) (u : Γ((tensorPowLeft L M k).obj, ⊤)),
      (tensorPowLeft L M k).obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op u =
        tensorPowLeftSection L M k (L.obj.nonvanishingLocus s)
          (L.obj.presheaf.map (L.obj.nonvanishingLocus s).leTop.op s) t ∧
      (tensorPowLeft L M k).obj.nonvanishingLocus u = M.obj.nonvanishingLocus t := by
  classical
  let Us : X.Opens := L.obj.nonvanishingLocus s
  have hchart (x : X) : ∃ W : X.affineOpens, x ∈ W.val ∧
      ∃ (T : X.Opens) (_ : SheafOfModules.free (R := X.ringCatSheaf.over T) PUnit ≅ L.obj.over T),
        W.val ≤ T := by
    obtain ⟨T, tr, hxT⟩ := Scheme.Modules.exists_mem_trivialization L.obj x
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWT⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hxT T.isOpen
    exact ⟨⟨W, hW⟩, hxW, T, tr, hWT⟩
  choose W hxW T tr hWT using hchart
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ ((W x).val : Set X))
    (fun x ↦ (W x).val.isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxW x⟩)
  have hFcov : (⊤ : X.Opens) ≤ ⨆ i : F, (W i.val).val := fun x _ ↦ by
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨z, hzF⟩, hxz⟩
  let e (i : F) : Γ(L.obj, (W i.val).val) := L.obj.presheaf.map (homOfLE (hWT i.val)).op
    (Scheme.Modules.trivializationGenerator L.obj (tr i.val))
  let f (i : F) : Γ(X, (W i.val).val) := Scheme.Modules.trivializationCoordinate L.obj (tr i.val)
    (homOfLE (hWT i.val)) (L.obj.presheaf.map (W i.val).val.leTop.op s)
  have hsf (i : F) : L.obj.presheaf.map (W i.val).val.leTop.op s = f i • e i :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator L.obj (tr i.val)
      (homOfLE (hWT i.val)) (L.obj.presheaf.map (W i.val).val.leTop.op s)
  have hbasic (i : F) : X.basicOpen (f i) = (W i.val).val ⊓ Us := by
    rw [← Scheme.Modules.nonvanishingLocus_eq_basicOpen (tr i.val) (homOfLE (hWT i.val)),
      Scheme.Modules.nonvanishingLocus_map]
  have hext (i : F) := M.obj.exists_pow_smul_eq_map (W i.val).property (f i) (hbasic i) inf_le_left
    (M.obj.presheaf.map (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤ Us)).op t)
  choose m₀ v₀ hv₀ using hext
  let m : ℕ := Finset.univ.sup m₀ + 1
  have hm_pos : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have hm_ge (i : F) : m₀ i + 1 ≤ m :=
    Nat.succ_le_succ (Finset.le_sup (f := m₀) (Finset.mem_univ i))
  let v (i : F) : Γ(M.obj, (W i.val).val) := f i ^ (m - m₀ i) • v₀ i
  let w (i : F) : Γ((tensorPowLeft L M m).obj, (W i.val).val) :=
    tensorPowLeftSection L M m (W i.val).val (e i) (v i)
  let target₀ : Γ((tensorPowLeft L M m).obj, Us) :=
    tensorPowLeftSection L M m Us (L.obj.presheaf.map Us.leTop.op s) t
  have hw_res (i : F) : (tensorPowLeft L M m).obj.presheaf.map
      (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤ (W i.val).val)).op (w i) =
      (tensorPowLeft L M m).obj.presheaf.map
        (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤ Us)).op target₀ := by
    have hv_res : M.obj.presheaf.map (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤
        (W i.val).val)).op (v i) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤ (W i.val).val)).op (f i) ^ m •
          M.obj.presheaf.map (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤ Us)).op t := by
      rw [Scheme.Modules.map_smul, map_pow, ← hv₀ i, smul_smul, ← pow_add,
        Nat.sub_add_cancel (Nat.le_of_succ_le (hm_ge i))]
    have hs_res : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤ Us)).op
        (L.obj.presheaf.map Us.leTop.op s) =
        X.presheaf.map (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤ (W i.val).val)).op (f i) •
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤
              (W i.val).val)).op (e i) := by
      have htop : L.obj.presheaf.map (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤ Us)).op
          (L.obj.presheaf.map Us.leTop.op s) =
          L.obj.presheaf.map (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤ (W i.val).val)).op
            (L.obj.presheaf.map (W i.val).val.leTop.op s) := by
        rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
          ← Functor.map_comp]; rfl
      rw [htop, hsf i, Scheme.Modules.map_smul]
    dsimp only [w, target₀]; rw [map_tensorPowLeftSection, map_tensorPowLeftSection, hv_res,
      hs_res, tensorPowLeftSection_smul_right, tensorPowLeftSection_smul_left]
  have hw_le (i : F) : (tensorPowLeft L M m).obj.nonvanishingLocus (w i) ≤ Us := by
    rw [nonvanishingLocus_tensorPowLeftSection_of_pos L M hm_pos]
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (hm_ge i))
    have hq : v i = f i • (f i ^ r • v₀ i) := by dsimp [v]; rw [hr, pow_succ', mul_smul]
    rw [hq, Scheme.Modules.nonvanishingLocus_smul]
    exact inf_le_right.trans (inf_le_left.trans ((hbasic i).trans_le inf_le_right))
  obtain ⟨d, hcompat⟩ := exists_compatible_mulPowSection (fun i : F ↦ W i.val) L M m s e f hsf
    hbasic w target₀ hw_res
  let k : ℕ := m + d
  let z (i : F) : Γ((tensorPowLeft L M k).obj, (W i.val).val) :=
    mulPowSection L d (W i.val).val (L.obj.presheaf.map (W i.val).val.leTop.op s) (w i)
  let S_sheaf : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(tensorPowLeft L M k).obj.presheaf, (tensorPowLeft L M k).obj.isSheaf⟩
  obtain ⟨u, hu, -⟩ := S_sheaf.existsUnique_gluing' (fun i : F ↦ (W i.val).val) ⊤
    (fun i ↦ (W i.val).val.leTop) hFcov z hcompat
  have hu_res : (tensorPowLeft L M k).obj.presheaf.map Us.leTop.op u =
      tensorPowLeftSection L M k Us (L.obj.presheaf.map Us.leTop.op s) t := by
    refine TopCat.Sheaf.eq_of_locally_eq' S_sheaf
      (fun i : F ↦ (W i.val).val ⊓ Us) Us (fun i ↦ homOfLE inf_le_right)
      (by rw [← iSup_inf_eq]; exact le_inf (le_top.trans hFcov) le_rfl) _ _ fun i ↦ ?_
    change (tensorPowLeft L M k).obj.presheaf.map (homOfLE inf_le_right).op _ =
      (tensorPowLeft L M k).obj.presheaf.map (homOfLE inf_le_right).op _
    have hu_i : (tensorPowLeft L M k).obj.presheaf.map
        (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤ Us)).op
          ((tensorPowLeft L M k).obj.presheaf.map Us.leTop.op u) =
        (tensorPowLeft L M k).obj.presheaf.map
          (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤ (W i.val).val)).op (z i) := by
      rw [← hu i, ← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
    rw [hu_i]; dsimp only [z]
    have hs_eq : L.obj.presheaf.map (homOfLE (inf_le_left : (W i.val).val ⊓ Us ≤ (W i.val).val)).op
        (L.obj.presheaf.map (W i.val).val.leTop.op s) = L.obj.presheaf.map
          (homOfLE (inf_le_right : (W i.val).val ⊓ Us ≤
              Us)).op (L.obj.presheaf.map Us.leTop.op s) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]; rfl
    rw [map_mulPowSection, hw_res i, hs_eq, ← map_mulPowSection, mulPowSection_tensorPowLeftSection]
  have hu_le : (tensorPowLeft L M k).obj.nonvanishingLocus u ≤ Us := by
    intro x hx; obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hFcov (Opens.mem_top x))
    have hx' : x ∈ (W i.val).val ⊓ (tensorPowLeft L M k).obj.nonvanishingLocus u := ⟨hi, hx⟩
    rw [← Scheme.Modules.nonvanishingLocus_map, show (tensorPowLeft L M k).obj.presheaf.map
      (W i.val).val.leTop.op u = z i from hu i] at hx'
    exact hw_le i (nonvanishingLocus_mulPowSection_le L d (W i.val).val _ (w i) hx')
  have hu_nv : (tensorPowLeft L M k).obj.nonvanishingLocus u = M.obj.nonvanishingLocus t := by
    calc (tensorPowLeft L M k).obj.nonvanishingLocus u
        = Us ⊓ (tensorPowLeft L M k).obj.nonvanishingLocus u := (inf_eq_right.mpr hu_le).symm
      _ = (tensorPowLeft L M k).obj.nonvanishingLocus
            ((tensorPowLeft L M k).obj.presheaf.map Us.leTop.op u) :=
          (Scheme.Modules.nonvanishingLocus_map Us.leTop u).symm
      _ = (tensorPowLeft L M k).obj.nonvanishingLocus
            (tensorPowLeftSection L M k Us (L.obj.presheaf.map Us.leTop.op s) t) := by rw [hu_res]
      _ = L.obj.nonvanishingLocus (L.obj.presheaf.map Us.leTop.op s) ⊓
            M.obj.nonvanishingLocus t :=
          nonvanishingLocus_tensorPowLeftSection_of_pos L M (Nat.lt_of_lt_of_le Nat.one_pos
            (hm_pos.trans (Nat.le_add_right m d))) Us _ t
      _ = M.obj.nonvanishingLocus t := by
          rw [Scheme.Modules.nonvanishingLocus_map, inf_idem]
          exact inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le t)
  exact ⟨k, hm_pos.trans (Nat.le_add_right m d), u, hu_res, hu_nv⟩

/-- Isomorphism-class form of `exists_tensorPowLeftSection_nonvanishingLocus_eq`: on a
quasi-compact quasi-separated scheme, for any `t ∈ Γ(M.obj, X_s)` there exists `k ≥ 1` such that
every representative `E` of `[L]^k * [M]` admits a global section `u` with
`E.obj.nonvanishingLocus u = M.obj.nonvanishingLocus t`. -/
theorem exists_mk_eq_pow_mul_nonvanishingLocus_eq [CompactSpace X] [QuasiSeparatedSpace X]
    (L M : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) (t : Γ(M.obj, L.obj.nonvanishingLocus s)) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ E : InvertibleSheaf X,
      LineBundleClass.mk E = LineBundleClass.mk L ^ k * LineBundleClass.mk M →
        ∃ u : Γ(E.obj, ⊤), E.obj.nonvanishingLocus u = M.obj.nonvanishingLocus t := by
  obtain ⟨k, hk, u₀, -, hu₀⟩ := exists_tensorPowLeftSection_nonvanishingLocus_eq L M s t
  refine ⟨k, hk, fun E hE ↦ ?_⟩
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp ((mk_tensorPowLeft L M k).trans hE.symm)
  exact ⟨e.hom.app ⊤ u₀, (Scheme.Modules.nonvanishingLocus_hom_app e u₀).trans hu₀⟩

end SectionExtension
end InvertibleSheaf

namespace LineBundleClass

section BasisAndPermanence

variable {X Y : Scheme.{u}}

/-- **Affine nonvanishing neighborhood basis for an ample class.** If `a ∈ Pic(X)` is ample, then
for every open subset `U ⊆ X` and every point `x ∈ U` there exist `n > 0`, an invertible sheaf `L`
of class `aⁿ`, and `s ∈ Γ(L.obj, ⊤)` such that `x ∈ X_s`, `X_s ≤ U`, and `X_s` is affine. -/
theorem IsAmple.exists_mem_nonvanishingLocus_le {a : LineBundleClass X} (ha : a.IsAmple)
    {U : X.Opens} {x : X} (hxU : x ∈ U) :
    ∃ (n : ℕ) (_ : 0 < n) (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ n)
      (s : Γ(L.obj, ⊤)), x ∈ L.obj.nonvanishingLocus s ∧ L.obj.nonvanishingLocus s ≤ U ∧
        IsAffineOpen (L.obj.nonvanishingLocus s) := by
  have _ : CompactSpace X := ha.compactSpace
  have _ : QuasiSeparatedSpace X := ha.quasiSeparatedSpace
  obtain ⟨n₀, hn₀, L₀, hL₀, s₀, hx₀, hs₀⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  obtain ⟨r, hrU, hxr⟩ := hs₀.exists_basicOpen_le (⟨x, hxU⟩ : U) hx₀
  let O : InvertibleSheaf X := ⟨SheafOfModules.unit X.ringCatSheaf, inferInstance⟩
  have hO : LineBundleClass.mk O = 1 := mk_eq_one_iff.mpr ⟨Iso.refl _⟩
  let r' : Γ(O.obj, L₀.obj.nonvanishingLocus s₀) := r
  obtain ⟨k, hk, u, -, hu⟩ :=
    InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq L₀ O s₀ r'
  have hnv : (InvertibleSheaf.tensorPowLeft L₀ O k).obj.nonvanishingLocus u = X.basicOpen r :=
    hu.trans (Scheme.Modules.nonvanishingLocus_unit r)
  refine ⟨n₀ * k, Nat.mul_pos hn₀ hk, InvertibleSheaf.tensorPowLeft L₀ O k, ?_, u,
    hnv.symm ▸ hxr, hnv.symm ▸ hrU, hnv.symm ▸ hs₀.basicOpen r⟩
  rw [InvertibleSheaf.mk_tensorPowLeft, hL₀, hO, mul_one, ← pow_mul]

/-- The affine open subsets of the form `X_s` (for `n > 0`, `mk L = aⁿ`, `s ∈ Γ(L.obj, ⊤)`) form a
topological basis for `X` whenever `a ∈ Pic(X)` is ample. -/
theorem IsAmple.isBasis_affine_nonvanishingLocus {a : LineBundleClass X} (ha : a.IsAmple) :
    Opens.IsBasis { V : X.Opens | IsAffineOpen V ∧
      ∃ (n : ℕ) (_ : 0 < n) (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ n)
        (s : Γ(L.obj, ⊤)), L.obj.nonvanishingLocus s = V } := by
  refine Opens.isBasis_iff_nbhd.mpr fun {U x} hxU ↦ ?_
  obtain ⟨n, hn, L, hL, s, hxs, hsU, hsaff⟩ := ha.exists_mem_nonvanishingLocus_le hxU
  exact ⟨L.obj.nonvanishingLocus s, ⟨hsaff, n, hn, L, hL, s, rfl⟩, hxs, hsU⟩

/-- **Asymptotic global generation for ample classes.** If `a ∈ Pic(X)` is ample and `F` is any
invertible sheaf on `X`, there exists `N ≥ 1` such that for all `n ≥ N` and every representative `E`
of `aⁿ · [F]`, `E` is globally generated and `X` is covered by affine nonvanishing loci of global
sections of `E`. -/
theorem IsAmple.exists_forall_ge_isGloballyGenerated {a : LineBundleClass X} (ha : a.IsAmple)
    (F : InvertibleSheaf X) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ E : InvertibleSheaf X,
      LineBundleClass.mk E = a ^ n * LineBundleClass.mk F → E.IsGloballyGenerated ∧
        ∀ x : X, ∃ s : Γ(E.obj, ⊤),
          x ∈ E.obj.nonvanishingLocus s ∧ IsAffineOpen (E.obj.nonvanishingLocus s) := by
  classical
  have _ : CompactSpace X := ha.compactSpace
  have _ : QuasiSeparatedSpace X := ha.quasiSeparatedSpace
  obtain ⟨L₁, hL₁⟩ := mk_surjective a
  have hpt (z : X) : ∃ (V : X.Opens) (_ : z ∈ V) (_ : IsAffineOpen V) (Nz : ℕ) (_ : 1 ≤ Nz),
      ∀ n ≥ Nz, ∀ E : InvertibleSheaf X, LineBundleClass.mk E = a ^ n * LineBundleClass.mk F →
        ∃ u : Γ(E.obj, ⊤), E.obj.nonvanishingLocus u = V := by
    obtain ⟨VF, tF, hzF⟩ := Scheme.Modules.exists_mem_trivialization F.obj z
    obtain ⟨VL, tL, hzL⟩ := Scheme.Modules.exists_mem_trivialization L₁.obj z
    obtain ⟨mz, hmz, Lz, hLz, sz, hzs, hsVL, hsaff⟩ :=
      ha.exists_mem_nonvanishingLocus_le (U := VF ⊓ VL) ⟨hzF, hzL⟩
    let Vz : X.Opens := Lz.obj.nonvanishingLocus sz
    have hVzF : Vz ≤ VF := hsVL.trans inf_le_left
    have hVzL : Vz ≤ VL := hsVL.trans inf_le_right
    let eF : Γ(F.obj, Vz) := F.obj.presheaf.map (homOfLE hVzF).op
      (Scheme.Modules.trivializationGenerator F.obj tF)
    let eL : Γ(L₁.obj, Vz) := L₁.obj.presheaf.map (homOfLE hVzL).op
      (Scheme.Modules.trivializationGenerator L₁.obj tL)
    have heF : F.obj.nonvanishingLocus eF = Vz := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact inf_eq_left.mpr hVzF
    have heL : L₁.obj.nonvanishingLocus eL = Vz := by
      rw [Scheme.Modules.nonvanishingLocus_map,
        Scheme.Modules.nonvanishingLocus_trivializationGenerator]; exact inf_eq_left.mpr hVzL
    have hres_nat (j : ℕ) : ∃ q : ℕ, 1 ≤ q ∧ ∀ r ≥ q, ∀ E : InvertibleSheaf X,
        LineBundleClass.mk E = a ^ (r * mz + j) * LineBundleClass.mk F →
          ∃ u : Γ(E.obj, ⊤), E.obj.nonvanishingLocus u = Vz := by
      have htj : (InvertibleSheaf.tensorPowLeft L₁ F j).obj.nonvanishingLocus
          (InvertibleSheaf.tensorPowLeftSection L₁ F j Vz eL eF) = Vz := by
        rcases j.eq_zero_or_pos with rfl | hjp
        · exact heF
        · rw [InvertibleSheaf.nonvanishingLocus_tensorPowLeftSection_of_pos L₁ F hjp,
            heL, heF, inf_idem]
      let Gj := InvertibleSheaf.tensorPowLeft L₁ F j
      let tj : Γ(Gj.obj, Vz) := InvertibleSheaf.tensorPowLeftSection L₁ F j Vz eL eF
      obtain ⟨q, hq, u₀, -, hu₀⟩ :=
        InvertibleSheaf.exists_tensorPowLeftSection_nonvanishingLocus_eq Lz Gj sz tj
      have hu₀V : (InvertibleSheaf.tensorPowLeft Lz Gj q).obj.nonvanishingLocus u₀ = Vz :=
        hu₀.trans htj
      refine ⟨q, hq, fun r hr E hE ↦ ?_⟩
      let H := InvertibleSheaf.tensorPowLeft Lz Gj (q + (r - q))
      let u₁ : Γ(H.obj, ⊤) := InvertibleSheaf.mulPowSection Lz (r - q) ⊤ sz u₀
      have hu₁ : H.obj.nonvanishingLocus u₁ = Vz :=
        (InvertibleSheaf.nonvanishingLocus_mulPowSection_eq Lz (r - q) ⊤ sz u₀ hu₀V.le).trans hu₀V
      have hmkH : LineBundleClass.mk H = LineBundleClass.mk E := by
        rw [InvertibleSheaf.mk_tensorPowLeft, Nat.add_sub_of_le hr, hLz,
          InvertibleSheaf.mk_tensorPowLeft, hL₁, ← pow_mul, mul_comm mz r, ← mul_assoc, ← pow_add,
          hE]
      obtain ⟨e⟩ := mk_eq_mk_iff.mp hmkH
      exact ⟨e.hom.app ⊤ u₁, (Scheme.Modules.nonvanishingLocus_hom_app e u₁).trans hu₁⟩
    choose q hq hq_sec using fun j : Fin mz ↦ hres_nat j.val
    let j₀ : Fin mz := ⟨0, hmz⟩
    let Qz : ℕ := Finset.univ.sup q
    have hQz : 1 ≤ Qz := (hq j₀).trans (Finset.le_sup (f := q) (Finset.mem_univ j₀))
    refine ⟨Vz, hzs, hsaff, Qz * mz, Nat.mul_pos hQz hmz, fun n hn E hE ↦ ?_⟩
    let j : Fin mz := ⟨n % mz, Nat.mod_lt n hmz⟩
    have hr : q j ≤ n / mz :=
      (Finset.le_sup (f := q) (Finset.mem_univ j)).trans ((Nat.le_div_iff_mul_le hmz).mpr hn)
    have hdiv : n / mz * mz + j.val = n := by dsimp [j]; rw [mul_comm]; exact Nat.div_add_mod n mz
    exact hq_sec j (n / mz) hr E (hdiv.symm ▸ hE)
  choose Vz hzv hVaff Nz hNz hVz_sec using hpt
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ (Vz z : Set X))
    (fun z ↦ (Vz z).isOpen) (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hzv z⟩)
  refine ⟨max 1 (S.sup Nz), le_max_left _ _, fun n hn E hE ↦ ?_⟩
  have hcovE (x : X) : ∃ s : Γ(E.obj, ⊤),
      x ∈ E.obj.nonvanishingLocus s ∧ IsAffineOpen (E.obj.nonvanishingLocus s) := by
    obtain ⟨z, hzS, hxz⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    have hnz : Nz z ≤ n := (Finset.le_sup (f := Nz) hzS).trans ((le_max_right 1 _).trans hn)
    obtain ⟨u, hu⟩ := hVz_sec z n hnz E hE; exact ⟨u, hu.symm ▸ hxz, hu.symm ▸ hVaff z⟩
  exact ⟨InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦
    let ⟨s, hxs, _⟩ := hcovE x; ⟨s, hxs⟩, hcovE⟩

/-- Tensoring an ample class `a ∈ Pic(X)` with the class of a globally generated invertible sheaf
`M` yields an ample class `a * mk M`. -/
theorem IsAmple.mul_of_isGloballyGenerated {a : LineBundleClass X} (ha : a.IsAmple)
    {M : InvertibleSheaf X} (hM : M.IsGloballyGenerated) :
    (a * LineBundleClass.mk M).IsAmple :=
  ha.mul_mk_of_isGloballyGenerated hM

/-- **Pullback of an ample class along an affine morphism is ample.** -/
theorem IsAmple.pullback_of_isAffineHom (f : Y ⟶ X) [IsAffineHom f]
    {a : LineBundleClass X} (ha : a.IsAmple) : (LineBundleClass.pullback f a).IsAmple :=
  ha.pullback f

/-- Pullback of an ample class along a closed immersion is ample. -/
theorem IsAmple.pullback_of_isClosedImmersion (f : Y ⟶ X) [IsClosedImmersion f]
    {a : LineBundleClass X} (ha : a.IsAmple) : (LineBundleClass.pullback f a).IsAmple :=
  ha.pullback f

/-- Pullback of an ample class along a finite morphism is ample. -/
theorem IsAmple.pullback_of_isFinite (f : Y ⟶ X) [IsFinite f]
    {a : LineBundleClass X} (ha : a.IsAmple) : (LineBundleClass.pullback f a).IsAmple :=
  ha.pullback f

/-- **Pullback of an ample class along an open immersion from a quasi-compact scheme is ample.** -/
theorem IsAmple.pullback_of_isOpenImmersion (f : Y ⟶ X) [CompactSpace Y] [IsOpenImmersion f]
    {a : LineBundleClass X} (ha : a.IsAmple) : (LineBundleClass.pullback f a).IsAmple where
  compactSpace := inferInstance
  exists_isAffineOpen_nonvanishingLocus y := by
    obtain ⟨n, hn, L, hL, s, hfy, hsle, hsaff⟩ :=
      ha.exists_mem_nonvanishingLocus_le (show f.base y ∈ f.opensRange from ⟨y, rfl⟩)
    let L' := (InvertibleSheaf.pullback f).obj L
    let s' : Γ(L'.obj, ⊤) := f.pullbackSections L.obj ⊤ s
    have hL' : LineBundleClass.mk L' = (LineBundleClass.pullback f a) ^ n := by
      rw [← pullback_mk, hL, ← pullbackHom_apply, map_pow, pullbackHom_apply]
    have hs' : L'.obj.nonvanishingLocus s' = f ⁻¹ᵁ L.obj.nonvanishingLocus s :=
      InvertibleSheaf.nonvanishingLocus_pullbackSections f L ⊤ s
    have hpre_aff : IsAffineOpen (f ⁻¹ᵁ L.obj.nonvanishingLocus s) := by
      refine (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion f).mp ?_
      rw [f.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hsle]; exact hsaff
    exact ⟨n, hn, L', hL', s', hs'.symm ▸ hfy, hs'.symm ▸ hpre_aff⟩

/-- **Pullback of an ample class along any immersion from a quasi-compact scheme is ample.** -/
theorem IsAmple.pullback_of_isImmersion (f : Y ⟶ X) [CompactSpace Y] [IsImmersion f]
    {a : LineBundleClass X} (ha : a.IsAmple) : (LineBundleClass.pullback f a).IsAmple := by
  have _ : QuasiSeparatedSpace X := ha.quasiSeparatedSpace
  rw [← f.toImage_imageι, ← pullback_comp]
  exact (ha.pullback f.imageι).pullback_of_isOpenImmersion f.toImage

end BasisAndPermanence
end LineBundleClass

/-! ### Projective-line witnesses over a field -/

namespace projectiveLine

section Witnesses

variable (K : Type u) [Field K]

local notation "𝒜" => SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)

/-- On `ℙ¹_K` over any field `K`, Serre's twisting sheaf `𝒪(1)` is ample. -/
theorem isAmple_twistingSheaf_one :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsAmple :=
  TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (Fin 2 → K) Nat.one_pos

/-- On `ℙ¹_K` over any field `K`, every positive twisting sheaf `𝒪(d)` (`d > 0`) is ample. -/
theorem isAmple_twistingSheaf_of_pos {d : ℤ} (hd : 0 < d) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsAmple := by
  lift d to ℕ using hd.le
  exact TauCeti.SymmetricAlgebra.isAmple_twistingSheaf K (Fin 2 → K) (by omega)

/-- The projective line `ℙ¹_K` over any field `K` is not quasi-affine: its global regular functions
are constants (`Γ(ℙ¹_K, 𝒪) ≅ K`), whose basic opens `{⊥, ⊤}` cannot separate `[1 : 0]` from
`[0 : 1]`. -/
theorem not_isQuasiAffine : ¬ (projectiveLine K).IsQuasiAffine := by
  intro hqa
  let U : (projectiveLine K).Opens := (polynomialChartι K 0).opensRange
  let p₀ : Spec (.of (Polynomial K)) :=
    Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : K))) default
  obtain ⟨_, ⟨r, -, rfl⟩, hxr, hrU⟩ := Opens.isBasis_iff_nbhd.mp
    (Scheme.IsQuasiAffine.isBasis_basicOpen (projectiveLine K))
    (show (polynomialChartι K 0).base p₀ ∈ U from ⟨p₀, rfl⟩)
  obtain ⟨c, rfl⟩ := (bijective_baseRingToGlobalSections K).surjective r
  by_cases hc : c = 0
  · rw [hc, map_zero, Scheme.basicOpen_zero] at hxr; exact hxr
  · have hunit : IsUnit (Scheme.Modules.baseRingToGlobalSections K (projectiveLine K) c) :=
      (Ne.isUnit hc).map (Scheme.Modules.baseRingToGlobalSections K (projectiveLine K))
    rw [(projectiveLine K).basicOpen_of_isUnit hunit] at hrU
    exact infinity_notMem_range_polynomialChartι K (hrU (Opens.mem_top (infinity K)))

/-- On `ℙ¹_K` over any field `K`, the trivial line-bundle class `1 = [𝒪]` is not ample. -/
theorem not_isAmple_one : ¬ (1 : LineBundleClass (projectiveLine K)).IsAmple := by
  rw [LineBundleClass.isAmple_one_iff]; exact not_isQuasiAffine K

/-- On `ℙ¹_K` over any field `K`, no nonpositive twisting sheaf `𝒪(d)` (`d ≤ 0`) is ample. -/
theorem not_isAmple_twistingSheaf_of_nonpos {d : ℤ} (hd : d ≤ 0) :
    ¬ (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsAmple := by
  have hzpow (m : ℤ) := Proj.lineBundleClass_twistingSheaf_eq_zpow
    (fun i : ULift.{u} (Fin 2) ↦ coord K i.down) (fun i ↦ coord_mem K i.down)
    (by simpa only [iSup_ulift] using iSup_basicOpen_coord_eq_top K) m
  rcases eq_or_lt_of_le hd with rfl | hneg
  · rw [hzpow 0, zpow_zero]; exact not_isAmple_one K
  · intro h
    obtain ⟨n, hn, hsec⟩ := h.exists_pos_forall_mk_eq (infinity K)
    let Ldn : InvertibleSheaf (projectiveLine K) := ⟨Proj.twistingSheaf 𝒜 (d * n), inferInstance⟩
    have hmk : LineBundleClass.mk Ldn = LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K)) ^ n := by
      rw [hzpow (d * n), hzpow d, zpow_mul, zpow_natCast]
    obtain ⟨s, hinf, -⟩ := hsec Ldn hmk
    have hdn : d * (n : ℤ) < 0 := mul_neg_of_neg_of_pos hneg (Int.natCast_pos.mpr hn)
    have hs0 : s = 0 :=
      TauCeti.SymmetricAlgebra.twistingSheaf_top_eq_zero_of_neg hdn (Pi.basisFun K (Fin 2)) s
    rw [hs0, Scheme.Modules.nonvanishingLocus_zero] at hinf; exact hinf

/-- Complete characterization of ampleness for twisting sheaves on `ℙ¹_K`: `[𝒪(d)]` is ample if and
only if `0 < d`. -/
@[simp, grind =]
theorem isAmple_twistingSheaf_iff (d : ℤ) :
    (LineBundleClass.mk
      (⟨Proj.twistingSheaf 𝒜 d, inferInstance⟩ : InvertibleSheaf (projectiveLine K))).IsAmple ↔
      0 < d :=
  ⟨fun h ↦ lt_of_not_ge fun hd ↦ not_isAmple_twistingSheaf_of_nonpos K hd h,
    isAmple_twistingSheaf_of_pos K⟩

/-- The Picard group `Pic(ℙ¹_K)` over any field `K` is nontrivial (`[𝒪(1)] ≠ 1`). -/
instance instNontrivialLineBundleClass : Nontrivial (LineBundleClass (projectiveLine K)) :=
  ⟨⟨LineBundleClass.mk ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩, 1,
    fun h ↦ not_isAmple_one K (h ▸ isAmple_twistingSheaf_one K)⟩⟩

end Witnesses

/-- Positive non-vacuity witness on `ℙ¹_ℚ`: `[𝒪(1)] ∈ Pic(ℙ¹_ℚ)` is ample. -/
theorem exists_isAmple_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), a.IsAmple :=
  ⟨LineBundleClass.mk
    ⟨Proj.twistingSheaf (SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)) 1, inferInstance⟩,
    isAmple_twistingSheaf_one ℚ⟩

/-- Negative non-tautology witness on `ℙ¹_ℚ`: `1 = [𝒪] ∈ Pic(ℙ¹_ℚ)` is not ample. -/
theorem exists_not_isAmple_projectiveLine_rat :
    ∃ a : LineBundleClass (projectiveLine ℚ), ¬ a.IsAmple := ⟨1, not_isAmple_one ℚ⟩

end projectiveLine
end TauCeti.AlgebraicGeometry

end
