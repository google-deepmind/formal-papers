module

public import PaperLib.CategoryTheory.Groupoid.SymmetricActionCayley
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Cartan Space $\mathbb{k}^{n|m}$, Weyl Groupoid of $\mathfrak{gl}(n|m)$, and Sergeev-Veselov

This module formalizes the Cartan space $\mathbb{k}^{n|m}$ equipped with its standard
super-bilinear form, the isotropic root groupoid $\mathfrak{T}_{\mathrm{iso}}$, the full Weyl
groupoid $\mathfrak{W} = W \amalg (W \ltimes \mathfrak{T}_{\mathrm{iso}})$ of
$\mathfrak{gl}(n|m)$ for $W = S_n \times S_m$, and the deformed Sergeev-Veselov groupoid
actions at arbitrary parameter $\kappa \in \mathbb{k}$ (and scaled rational parameters $(p, q)$)
over any ring or field `𝕜 : Type u`:

1. **Cartan space $\mathbb{k}^{n|m}$ and super-bilinear form**:
   `SuperVec 𝕜 n m := (Fin n → 𝕜) × (Fin m → 𝕜)`, basis elements `epsVec`, `deltaVec`,
   isotropic roots `rootVec`, constant supervectors `constSuperVec`, and the super-bilinear form
   `superForm` with basis orthogonality (`superForm_eps_eps`, `superForm_delta_delta`,
   `superForm_eps_delta`) and root evaluation `superForm_root_eq`.
2. **Isotropic Weyl groupoid $\mathfrak{T}_{\mathrm{iso}}$ and Weyl groupoid $\mathfrak{W}$**:
   `IsoRoot n m` indexing $\Delta_{\mathrm{iso}} = \Delta_1^+ \sqcup (-\Delta_1^+)$, its groupoid
   `instGroupoidIsoRoot` with non-identity morphisms `rhoMor`, the even Weyl group
   `WeylGroup n m := Equiv.Perm (Fin n) × Equiv.Perm (Fin m)` acting via `weylActVec`,
   `weylActRoot`, `weylActHom` preserving `superForm` (`superForm_weylActVec`), and the full
   Weyl groupoid `WeylGroupoidObj n m` with `instGroupoidWeylGroupoid`.
3. **Sergeev-Veselov groupoid actions and scaling equivariance**:
   the standard-parameter actions `svTIsoAction 𝕜 n m κ` and `svWeylAction 𝕜 n m κ`, the
   scaled actions `svScaledAction 𝕜 n m p q` and `svScaledWeylAction 𝕜 n m p q`, orbit
   decomposition `orbitSet_svWeylAction` (`svWeylAction_orbit_finite_iff`,
   `svScaledWeylAction_orbit_finite_iff`), and scaling equivariant bijections
   `isEquivariantBijection_svTIso_svScaled` and `isEquivariantBijection_svTIsoWeyl_svScaledWeyl`
   at $\kappa = -p/q$.

## Main declarations

- `LieSuperalgebra.SuperVec`, `LieSuperalgebra.epsVec`, `LieSuperalgebra.deltaVec`,
  `LieSuperalgebra.rootVec`, `LieSuperalgebra.constSuperVec`, `LieSuperalgebra.superForm`,
  `LieSuperalgebra.superForm_root_eq`.
- `LieSuperalgebra.IsoRoot`, `LieSuperalgebra.IsoRootHom`,
  `LieSuperalgebra.instGroupoidIsoRoot`, `LieSuperalgebra.rhoMor`.
- `LieSuperalgebra.WeylGroup`, `LieSuperalgebra.weylActVec`, `LieSuperalgebra.weylActRoot`,
  `LieSuperalgebra.weylActHom`, `LieSuperalgebra.superForm_weylActVec`,
  `LieSuperalgebra.WeylGroupoidObj`, `LieSuperalgebra.WeylGroupoidHom`,
  `LieSuperalgebra.instGroupoidWeylGroupoid`.
- `LieSuperalgebra.svTIsoRootVec`, `LieSuperalgebra.svTIsoHyperplane`,
  `LieSuperalgebra.svTIsoStep`, `LieSuperalgebra.svTIsoAction`, `LieSuperalgebra.svWeylAction`,
  `LieSuperalgebra.orbitSet_svWeylAction`, `LieSuperalgebra.svWeylAction_orbit_finite_iff`.
- `LieSuperalgebra.svScaledRootVec`, `LieSuperalgebra.svScaledHyperplane`,
  `LieSuperalgebra.svScaledStep`, `LieSuperalgebra.svScaledAction`,
  `LieSuperalgebra.svScaledWeylAction`, `LieSuperalgebra.orbitSet_svScaledWeylAction`,
  `LieSuperalgebra.svScaledWeylAction_orbit_finite_iff`, `LieSuperalgebra.superVecScaleEquiv`,
  `LieSuperalgebra.isEquivariantBijection_svTIso_svScaled`,
  `LieSuperalgebra.isEquivariantBijection_svTIsoWeyl_svScaledWeyl`.

## References

* Ian M. Musson, *Young diagrams, deformed Calogero-Moser systems and Cayley graphs*,
  arXiv:2412.16259 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace LieSuperalgebra

open CategoryTheory

section CartanSpace

universe u

/-- An element $\Lambda = (a_1,\dots,a_n \mid b_1,\dots,b_m) = \sum_{i=1}^n a_i \varepsilon_i
- \sum_{j=1}^m b_j \delta_j$ of the Cartan space $\mathbb{k}^{n|m}$. -/
abbrev SuperVec (𝕜 : Type u) (n m : ℕ) : Type u :=
  (Fin n → 𝕜) × (Fin m → 𝕜)

/-- The basis element $\varepsilon_i \in \mathbb{k}^{n|m}$. -/
def epsVec (𝕜 : Type u) [Zero 𝕜] [One 𝕜] {n m : ℕ} (i : Fin n) : SuperVec 𝕜 n m :=
  (Pi.single i 1, 0)

/-- Unfolding of `epsVec`. -/
theorem epsVec_def (𝕜 : Type u) [Zero 𝕜] [One 𝕜] {n m : ℕ} (i : Fin n) :
    epsVec 𝕜 (m := m) i = (Pi.single i 1, 0) := by rfl

/-- The basis element $\delta_j \in \mathbb{k}^{n|m}$, represented with `-1` in the $j$-th
right coordinate so that $(a \mid b) = \sum a_i \varepsilon_i - \sum b_j \delta_j$. -/
def deltaVec (𝕜 : Type u) [Zero 𝕜] [One 𝕜] [Neg 𝕜] {n m : ℕ} (j : Fin m) : SuperVec 𝕜 n m :=
  (0, Pi.single j (-1))

/-- Unfolding of `deltaVec`. -/
theorem deltaVec_def (𝕜 : Type u) [Zero 𝕜] [One 𝕜] [Neg 𝕜] {n m : ℕ} (j : Fin m) :
    deltaVec 𝕜 (n := n) j = (0, Pi.single j (-1)) := by rfl

/-- The isotropic root vector $\alpha = \varepsilon_i - \delta_j \in \mathbb{k}^{n|m}$. -/
def rootVec (𝕜 : Type u) [Zero 𝕜] [One 𝕜] {n m : ℕ} (i : Fin n) (j : Fin m) :
    SuperVec 𝕜 n m :=
  (Pi.single i 1, Pi.single j 1)

/-- Unfolding of `rootVec`. -/
theorem rootVec_def (𝕜 : Type u) [Zero 𝕜] [One 𝕜] {n m : ℕ} (i : Fin n) (j : Fin m) :
    rootVec 𝕜 i j = (Pi.single i 1, Pi.single j 1) := by rfl

/-- Constant supervector $\mathbf{c} = (c,\dots,c \mid c,\dots,c) \in \mathbb{k}^{n|m}$. -/
def constSuperVec {𝕜 : Type u} {n m : ℕ} (c : 𝕜) : SuperVec 𝕜 n m :=
  (fun _ ↦ c, fun _ ↦ c)

/-- Unfolding of `constSuperVec`. -/
theorem constSuperVec_def {𝕜 : Type u} {n m : ℕ} (c : 𝕜) :
    (constSuperVec c : SuperVec 𝕜 n m) = (fun _ ↦ c, fun _ ↦ c) := by rfl

/-- First component of `constSuperVec`. -/
@[simp, grind =]
theorem constSuperVec_fst {𝕜 : Type u} {n m : ℕ} (c : 𝕜) (i : Fin n) :
    (constSuperVec c : SuperVec 𝕜 n m).1 i = c := by rfl

/-- Second component of `constSuperVec`. -/
@[simp, grind =]
theorem constSuperVec_snd {𝕜 : Type u} {n m : ℕ} (c : 𝕜) (j : Fin m) :
    (constSuperVec c : SuperVec 𝕜 n m).2 j = c := by rfl

/-- The standard super-bilinear form $(\Lambda, \Lambda') = \sum_{i=1}^n a_i a'_i -
\sum_{j=1}^m b_j b'_j$ on $\mathbb{k}^{n|m}$. -/
def superForm {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (Λ Λ' : SuperVec 𝕜 n m) : 𝕜 :=
  (∑ i : Fin n, Λ.1 i * Λ'.1 i) - (∑ j : Fin m, Λ.2 j * Λ'.2 j)

/-- Unfolding of `superForm`. -/
theorem superForm_def {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (Λ Λ' : SuperVec 𝕜 n m) :
    superForm Λ Λ' = (∑ i : Fin n, Λ.1 i * Λ'.1 i) - (∑ j : Fin m, Λ.2 j * Λ'.2 j) := by
  rfl

/-- Symmetry of `superForm` over a commutative ring. -/
theorem superForm_comm {𝕜 : Type u} [CommRing 𝕜] {n m : ℕ} (Λ Λ' : SuperVec 𝕜 n m) :
    superForm Λ Λ' = superForm Λ' Λ := by
  simp only [superForm, mul_comm]

/-- Left additivity of `superForm`. -/
theorem superForm_add_left {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (Λ₁ Λ₂ Λ' : SuperVec 𝕜 n m) :
    superForm (Λ₁ + Λ₂) Λ' = superForm Λ₁ Λ' + superForm Λ₂ Λ' := by
  simp only [superForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
    Finset.sum_add_distrib]
  abel

/-- Right additivity of `superForm`. -/
theorem superForm_add_right {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (Λ Λ'₁ Λ'₂ : SuperVec 𝕜 n m) :
    superForm Λ (Λ'₁ + Λ'₂) = superForm Λ Λ'₁ + superForm Λ Λ'₂ := by
  simp only [superForm, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]
  abel

/-- Left homogeneity of `superForm` under scalar multiplication. -/
theorem superForm_smul_left {𝕜 : Type u} [Ring 𝕜] {n m : ℕ}
    (c : 𝕜) (Λ Λ' : SuperVec 𝕜 n m) :
    superForm (c • Λ) Λ' = c * superForm Λ Λ' := by
  simp only [superForm, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← Finset.mul_sum, mul_sub]

/-- Basis orthogonality $(\varepsilon_i, \varepsilon_{i'}) = \delta_{i, i'}$. -/
@[simp]
theorem superForm_eps_eps {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (i i' : Fin n) :
    superForm (epsVec 𝕜 (m := m) i) (epsVec 𝕜 (m := m) i') = if i = i' then 1 else 0 := by
  classical
  simp only [superForm, epsVec, Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp [Pi.single_apply]
  · intro k _ hki
    simp [Pi.single_apply, hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Basis orthogonality $(\delta_j, \delta_{j'}) = -\delta_{j, j'}$. -/
@[simp]
theorem superForm_delta_delta {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (j j' : Fin m) :
    superForm (deltaVec 𝕜 (n := n) j) (deltaVec 𝕜 (n := n) j') =
      if j = j' then -1 else 0 := by
  classical
  simp only [superForm, deltaVec, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub]
  rw [Finset.sum_eq_single j]
  · by_cases h : j = j' <;> simp [h]
  · intro k _ hkj
    simp [Pi.single_apply, hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Basis orthogonality $(\varepsilon_i, \delta_j) = 0$. -/
@[simp]
theorem superForm_eps_delta {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (i : Fin n) (j : Fin m) :
    superForm (epsVec 𝕜 (m := m) i) (deltaVec 𝕜 (n := n) j) = 0 := by
  simp [superForm, epsVec, deltaVec]

/-- Evaluation of the super-bilinear form on an isotropic root:
$(\Lambda, \varepsilon_i - \delta_j) = a_i - b_j$. -/
@[simp, grind =]
theorem superForm_root_eq {𝕜 : Type u} [Ring 𝕜] {n m : ℕ}
    (Λ : SuperVec 𝕜 n m) (i : Fin n) (j : Fin m) :
    superForm Λ (rootVec 𝕜 i j) = Λ.1 i - Λ.2 j := by
  classical
  simp only [superForm, rootVec, Pi.single_apply]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end CartanSpace

section WeylGroupoidDef

universe u

/-- An isotropic root in $\Delta_{\mathrm{iso}} = \Delta_1^+ \sqcup (-\Delta_1^+)$ for
$\mathfrak{gl}(n|m)$: `isPos = true` represents $+\alpha = \varepsilon_i - \delta_j \in \Delta_1^+$
and `isPos = false` represents $-\alpha = -(\varepsilon_i - \delta_j)$. -/
@[ext]
structure IsoRoot (n m : ℕ) where
  /-- `true` for a positive odd root $\varepsilon_i - \delta_j$, `false` for its negative. -/
  isPos : Bool
  /-- Row index $i \in \{0, \dots, n-1\}$ corresponding to $\varepsilon_{i+1}$. -/
  row : Fin n
  /-- Column index $j \in \{0, \dots, m-1\}$ corresponding to $\delta_{j+1}$. -/
  col : Fin m
  deriving DecidableEq

namespace IsoRoot

/-- The positive isotropic root $\varepsilon_i - \delta_j \in \Delta_1^+$. -/
def pos {n m : ℕ} (i : Fin n) (j : Fin m) : IsoRoot n m :=
  ⟨true, i, j⟩

/-- Unfolding of `IsoRoot.pos`. -/
theorem pos_def {n m : ℕ} (i : Fin n) (j : Fin m) :
    IsoRoot.pos i j = ⟨true, i, j⟩ := by rfl

/-- The negative isotropic root $-(\varepsilon_i - \delta_j) \in -\Delta_1^+$. -/
def neg {n m : ℕ} (i : Fin n) (j : Fin m) : IsoRoot n m :=
  ⟨false, i, j⟩

/-- Unfolding of `IsoRoot.neg`. -/
theorem neg_def {n m : ℕ} (i : Fin n) (j : Fin m) :
    IsoRoot.neg i j = ⟨false, i, j⟩ := by rfl

/-- Negation of an isotropic root flips `isPos`. -/
def negate {n m : ℕ} (r : IsoRoot n m) : IsoRoot n m :=
  ⟨!r.isPos, r.row, r.col⟩

/-- Unfolding of `IsoRoot.negate`. -/
theorem negate_def {n m : ℕ} (r : IsoRoot n m) :
    r.negate = ⟨!r.isPos, r.row, r.col⟩ := by rfl

@[simp, grind =]
theorem negate_negate {n m : ℕ} (r : IsoRoot n m) : r.negate.negate = r := by
  cases r with
  | mk b i j => simp [negate]

@[simp, grind =]
theorem negate_pos {n m : ℕ} (i : Fin n) (j : Fin m) :
    (pos (m := m) i j).negate = neg i j := by rfl

@[simp, grind =]
theorem negate_neg {n m : ℕ} (i : Fin n) (j : Fin m) :
    (neg (m := m) i j).negate = pos i j := by rfl

theorem negate_ne_self {n m : ℕ} (r : IsoRoot n m) : r.negate ≠ r := by
  intro h
  have hb := congrArg IsoRoot.isPos h
  cases r with
  | mk b i j => cases b <;> simp [negate] at hb

theorem apply_negate_bool {n m : ℕ} (b₁ b₂ : Bool) (r : IsoRoot n m) :
    (if b₂ then (if b₁ then r.negate else r).negate else (if b₁ then r.negate else r)) =
      if b₁ ^^ b₂ then r.negate else r := by
  cases b₁ <;> cases b₂ <;> simp

end IsoRoot

/-- Morphisms in the isotropic Weyl groupoid $\mathfrak{T}_{\mathrm{iso}}$ from `r` to `s`:
`b = false` encodes the identity `r ⟶ r`, and `b = true` encodes the non-identity odd reflection
morphism $\rho_r : r \to r.\mathrm{negate}$. -/
abbrev IsoRootHom {n m : ℕ} (r s : IsoRoot n m) : Type :=
  { b : Bool // (if b then r.negate else r) = s }

/-- The isotropic Weyl groupoid $\mathfrak{T}_{\mathrm{iso}}$ as a `CategoryTheory.Groupoid` on
`IsoRoot n m`. -/
@[expose, instance_reducible]
def instGroupoidIsoRoot (n m : ℕ) : Groupoid.{0} (IsoRoot n m) where
  Hom := IsoRootHom
  id r := ⟨false, rfl⟩
  comp {r s t} f g :=
    ⟨f.val ^^ g.val, by
      rw [← IsoRoot.apply_negate_bool f.val g.val r, f.property, g.property]⟩
  inv {r s} f :=
    ⟨f.val, by
      rcases f with ⟨b, rfl⟩
      cases b <;> simp⟩
  id_comp f := Subtype.ext (Bool.false_xor f.val)
  comp_id f := Subtype.ext (Bool.xor_false f.val)
  assoc f g h := Subtype.ext (Bool.xor_assoc f.val g.val h.val)
  inv_comp f := Subtype.ext (Bool.xor_self f.val)
  comp_inv f := Subtype.ext (Bool.xor_self f.val)

attribute [instance] instGroupoidIsoRoot

/-- The non-identity morphism $\rho_r : r \longrightarrow r.\mathrm{negate}$ in
$\mathfrak{T}_{\mathrm{iso}}$. -/
def rhoMor {n m : ℕ} (r : IsoRoot n m) : r ⟶ r.negate :=
  ⟨true, rfl⟩

/-- Characterization of `rhoMor`. -/
@[simp, grind =]
theorem rhoMor_val {n m : ℕ} (r : IsoRoot n m) : (rhoMor r).val = true := by rfl

private theorem isoRoot_id_val {n m : ℕ} (r : IsoRoot n m) :
    (𝟙 r : r ⟶ r).val = false := by rfl

private theorem isoRoot_comp_val {n m : ℕ} {r s t : IsoRoot n m} (f : r ⟶ s) (g : s ⟶ t) :
    (f ≫ g).val = (f.val ^^ g.val) := by rfl

/-- The Weyl group $W = S_n \times S_m$ of the even part of $\mathfrak{gl}(n|m)$. -/
abbrev WeylGroup (n m : ℕ) : Type :=
  Equiv.Perm (Fin n) × Equiv.Perm (Fin m)

/-- Natural permutation action of $W = S_n \times S_m$ on $\mathbb{k}^{n|m}$. -/
def weylActVec {𝕜 : Type u} {n m : ℕ} (w : WeylGroup n m) (Λ : SuperVec 𝕜 n m) :
    SuperVec 𝕜 n m :=
  (fun i ↦ Λ.1 (w.1.symm i), fun j ↦ Λ.2 (w.2.symm j))

/-- Unfolding of `weylActVec`. -/
theorem weylActVec_def {𝕜 : Type u} {n m : ℕ} (w : WeylGroup n m) (Λ : SuperVec 𝕜 n m) :
    weylActVec w Λ = (fun i ↦ Λ.1 (w.1.symm i), fun j ↦ Λ.2 (w.2.symm j)) := by rfl

@[simp, grind =]
theorem weylActVec_fst {𝕜 : Type u} {n m : ℕ} (w : WeylGroup n m) (Λ : SuperVec 𝕜 n m)
    (i : Fin n) :
    (weylActVec w Λ).1 i = Λ.1 (w.1.symm i) := by rfl

@[simp, grind =]
theorem weylActVec_snd {𝕜 : Type u} {n m : ℕ} (w : WeylGroup n m) (Λ : SuperVec 𝕜 n m)
    (j : Fin m) :
    (weylActVec w Λ).2 j = Λ.2 (w.2.symm j) := by rfl

@[simp, grind =]
theorem weylActVec_one {𝕜 : Type u} {n m : ℕ} (Λ : SuperVec 𝕜 n m) :
    weylActVec (1 : WeylGroup n m) Λ = Λ := by rfl

@[simp, grind =]
theorem weylActVec_mul {𝕜 : Type u} {n m : ℕ} (w₁ w₂ : WeylGroup n m) (Λ : SuperVec 𝕜 n m) :
    weylActVec (w₁ * w₂) Λ = weylActVec w₁ (weylActVec w₂ Λ) := by
  ext i <;> rfl

@[simp]
theorem weylActVec_add {𝕜 : Type u} [Add 𝕜] {n m : ℕ} (w : WeylGroup n m)
    (Λ₁ Λ₂ : SuperVec 𝕜 n m) :
    weylActVec w (Λ₁ + Λ₂) = weylActVec w Λ₁ + weylActVec w Λ₂ := by
  ext i <;> rfl

@[simp]
theorem weylActVec_sub {𝕜 : Type u} [Sub 𝕜] {n m : ℕ} (w : WeylGroup n m)
    (Λ₁ Λ₂ : SuperVec 𝕜 n m) :
    weylActVec w (Λ₁ - Λ₂) = weylActVec w Λ₁ - weylActVec w Λ₂ := by
  ext i <;> rfl

@[simp]
theorem weylActVec_const {𝕜 : Type u} {n m : ℕ} (w : WeylGroup n m) (c : 𝕜) :
    weylActVec w (constSuperVec c : SuperVec 𝕜 n m) = constSuperVec c := by
  ext i <;> rfl

theorem weylActVec_injective {𝕜 : Type u} {n m : ℕ} (w : WeylGroup n m) :
    Function.Injective (weylActVec (𝕜 := 𝕜) w) := by
  intro Λ₁ Λ₂ h
  have h' := congrArg (weylActVec w⁻¹) h
  simpa [← weylActVec_mul] using h'

/-- Natural permutation action of $W = S_n \times S_m$ on `IsoRoot n m`. -/
def weylActRoot {n m : ℕ} (w : WeylGroup n m) (r : IsoRoot n m) : IsoRoot n m :=
  ⟨r.isPos, w.1 r.row, w.2 r.col⟩

/-- Unfolding of `weylActRoot`. -/
theorem weylActRoot_def {n m : ℕ} (w : WeylGroup n m) (r : IsoRoot n m) :
    weylActRoot w r = ⟨r.isPos, w.1 r.row, w.2 r.col⟩ := by rfl

@[simp, grind =]
theorem weylActRoot_isPos {n m : ℕ} (w : WeylGroup n m) (r : IsoRoot n m) :
    (weylActRoot w r).isPos = r.isPos := by rfl

@[simp, grind =]
theorem weylActRoot_row {n m : ℕ} (w : WeylGroup n m) (r : IsoRoot n m) :
    (weylActRoot w r).row = w.1 r.row := by rfl

@[simp, grind =]
theorem weylActRoot_col {n m : ℕ} (w : WeylGroup n m) (r : IsoRoot n m) :
    (weylActRoot w r).col = w.2 r.col := by rfl

@[simp, grind =]
theorem weylActRoot_one {n m : ℕ} (r : IsoRoot n m) :
    weylActRoot (1 : WeylGroup n m) r = r := by rfl

@[simp, grind =]
theorem weylActRoot_mul {n m : ℕ} (w₁ w₂ : WeylGroup n m) (r : IsoRoot n m) :
    weylActRoot (w₁ * w₂) r = weylActRoot w₁ (weylActRoot w₂ r) := by rfl

@[simp, grind =]
theorem weylActRoot_negate {n m : ℕ} (w : WeylGroup n m) (r : IsoRoot n m) :
    weylActRoot w r.negate = (weylActRoot w r).negate := by rfl

/-- Action of $W$ on morphisms of $\mathfrak{T}_{\mathrm{iso}}$. -/
def weylActHom {n m : ℕ} (w : WeylGroup n m) {r s : IsoRoot n m} (f : r ⟶ s) :
    weylActRoot w r ⟶ weylActRoot w s :=
  ⟨f.val, by
    rcases f with ⟨b, rfl⟩
    cases b <;> simp [weylActRoot_def, IsoRoot.negate_def]⟩

@[simp, grind =]
theorem weylActHom_val {n m : ℕ} (w : WeylGroup n m) {r s : IsoRoot n m} (f : r ⟶ s) :
    (weylActHom w f).val = f.val := by rfl

/-- `W`-invariance of the super-bilinear form `superForm` on $\mathbb{k}^{n|m}$. -/
theorem superForm_weylActVec {𝕜 : Type u} [Ring 𝕜] {n m : ℕ}
    (w : WeylGroup n m) (Λ Λ' : SuperVec 𝕜 n m) :
    superForm (weylActVec w Λ) (weylActVec w Λ') = superForm Λ Λ' := by
  simp only [superForm, weylActVec]
  congr 1
  · exact Equiv.sum_comp w.1.symm fun i ↦ Λ.1 i * Λ'.1 i
  · exact Equiv.sum_comp w.2.symm fun j ↦ Λ.2 j * Λ'.2 j

/-- Evaluation of `superForm (weylActVec w Λ)` on `rootVec 𝕜 (weylActRoot w r).row ...`. -/
theorem superForm_weylActVec_root {𝕜 : Type u} [Ring 𝕜] {n m : ℕ}
    (w : WeylGroup n m) (Λ : SuperVec 𝕜 n m) (r : IsoRoot n m) :
    superForm (weylActVec w Λ) (rootVec 𝕜 (weylActRoot w r).row (weylActRoot w r).col) =
      superForm Λ (rootVec 𝕜 r.row r.col) := by
  simp [superForm_root_eq, weylActVec, weylActRoot]

/-- Objects of the Weyl groupoid $\mathfrak{W} = W \amalg (W \ltimes \mathfrak{T}_{\mathrm{iso}})$:
`Sum.inl ()` is the single base object `[W]` and `Sum.inr r` is an object of
$W \ltimes \mathfrak{T}_{\mathrm{iso}}$. -/
abbrev WeylGroupoidObj (n m : ℕ) : Type :=
  Unit ⊕ IsoRoot n m

/-- Morphisms in the Weyl groupoid
$\mathfrak{W} = W \amalg (W \ltimes \mathfrak{T}_{\mathrm{iso}})$. -/
abbrev WeylGroupoidHom {n m : ℕ} : WeylGroupoidObj n m → WeylGroupoidObj n m → Type
  | Sum.inl _, Sum.inl _ => WeylGroup n m
  | Sum.inr r, Sum.inr s => Σ w : WeylGroup n m, weylActRoot w r ⟶ s
  | _, _ => PEmpty

private theorem sigma_weylHom_eq {n m : ℕ} {r s : IsoRoot n m} {w₁ w₂ : WeylGroup n m}
    (hw : w₁ = w₂) (s₁ : weylActRoot w₁ r ⟶ s) (s₂ : weylActRoot w₂ r ⟶ s)
    (hs : s₁.val = s₂.val) :
    (⟨w₁, s₁⟩ : Σ w, weylActRoot w r ⟶ s) = ⟨w₂, s₂⟩ := by
  subst hw
  cases s₁
  cases s₂
  cases hs
  rfl

/-- Groupoid structure on $\mathfrak{W} = W \amalg (W \ltimes \mathfrak{T}_{\mathrm{iso}})$. -/
@[expose, instance_reducible]
def instGroupoidWeylGroupoid (n m : ℕ) : Groupoid.{0} (WeylGroupoidObj n m) where
  Hom := WeylGroupoidHom
  id
    | Sum.inl _ => (1 : WeylGroup n m)
    | Sum.inr r => ⟨1, ⟨false, weylActRoot_one r⟩⟩
  comp {X Y Z} f g :=
    match X, Y, Z, f, g with
    | Sum.inl _, Sum.inl _, Sum.inl _, w₁, w₂ => w₂ * w₁
    | Sum.inr r, Sum.inr s, Sum.inr t, ⟨w₁, s₁⟩, ⟨w₂, s₂⟩ =>
      ⟨w₂ * w₁, ⟨s₁.val ^^ s₂.val, by
        rcases s₁ with ⟨b₁, hb₁⟩
        rcases s₂ with ⟨b₂, hb₂⟩
        cases b₁ <;> cases b₂ <;>
          simp only [Bool.false_eq_true, Bool.xor_false, Bool.false_xor, Bool.xor_self,
            ↓reduceIte, weylActRoot_mul] at hb₁ hb₂ ⊢
        · rw [hb₁]; exact hb₂
        · rw [hb₁]; exact hb₂
        · rw [← hb₁, weylActRoot_negate] at hb₂; exact hb₂
        · rw [← hb₁, weylActRoot_negate, IsoRoot.negate_negate] at hb₂; exact hb₂⟩⟩
  inv {X Y} f :=
    match X, Y, f with
    | Sum.inl _, Sum.inl _, w => w⁻¹
    | Sum.inr r, Sum.inr s, ⟨w, s₁⟩ =>
      ⟨w⁻¹, ⟨s₁.val, by
        rcases s₁ with ⟨b, hb⟩
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢
        · rw [← hb, ← weylActRoot_mul, inv_mul_cancel, weylActRoot_one]
        · rw [← hb, weylActRoot_negate, ← weylActRoot_mul, inv_mul_cancel, weylActRoot_one,
            IsoRoot.negate_negate]⟩⟩
  id_comp {X Y} f := by
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
    · exact mul_one f
    · rcases f with ⟨w, s₁⟩
      exact sigma_weylHom_eq (mul_one w) _ _ (Bool.false_xor s₁.val)
  comp_id {X Y} f := by
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
    · exact one_mul f
    · rcases f with ⟨w, s₁⟩
      exact sigma_weylHom_eq (one_mul w) _ _ (Bool.xor_false s₁.val)
  assoc {W₁ X Y Z} f g h := by
    rcases W₁ with ⟨⟩ | r₁ <;> rcases X with ⟨⟩ | r₂ <;>
      rcases Y with ⟨⟩ | r₃ <;> rcases Z with ⟨⟩ | r₄ <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h
    · exact mul_assoc h g f
    · rcases f with ⟨w₁, s₁⟩
      rcases g with ⟨w₂, s₂⟩
      rcases h with ⟨w₃, s₃⟩
      exact sigma_weylHom_eq (mul_assoc w₃ w₂ w₁) _ _ (Bool.xor_assoc s₁.val s₂.val s₃.val)
  inv_comp {X Y} f := by
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
    · exact mul_inv_cancel f
    · rcases f with ⟨w, s₁⟩
      exact sigma_weylHom_eq (mul_inv_cancel w) _ _ (Bool.xor_self s₁.val)
  comp_inv {X Y} f := by
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
    · exact inv_mul_cancel f
    · rcases f with ⟨w, s₁⟩
      exact sigma_weylHom_eq (inv_mul_cancel w) _ _ (Bool.xor_self s₁.val)

attribute [instance] instGroupoidWeylGroupoid

private theorem weylGroupoid_id_inr_fst {n m : ℕ} (r : IsoRoot n m) :
    ((𝟙 (Sum.inr r : WeylGroupoidObj n m) :
      Σ w : WeylGroup n m, weylActRoot w r ⟶ r)).1 = (1 : WeylGroup n m) := by rfl

private theorem weylGroupoid_id_inr_snd_val {n m : ℕ} (r : IsoRoot n m) :
    ((𝟙 (Sum.inr r : WeylGroupoidObj n m) :
      Σ w : WeylGroup n m, weylActRoot w r ⟶ r)).2.val = false := by rfl

private theorem weylGroupoid_comp_inr_fst {n m : ℕ} {r s t : IsoRoot n m}
    (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (g : (Sum.inr s : WeylGroupoidObj n m) ⟶ Sum.inr t) :
    (f ≫ g).1 = g.1 * f.1 := by
  rcases f with ⟨w₁, s₁⟩
  rcases g with ⟨w₂, s₂⟩
  rfl

private theorem weylGroupoid_comp_inr_snd_val {n m : ℕ} {r s t : IsoRoot n m}
    (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (g : (Sum.inr s : WeylGroupoidObj n m) ⟶ Sum.inr t) :
    (f ≫ g).2.val = (f.2.val ^^ g.2.val) := by
  rcases f with ⟨w₁, s₁⟩
  rcases g with ⟨w₂, s₂⟩
  rfl

private theorem weylGroupoid_inv_inr_fst {n m : ℕ} {r s : IsoRoot n m}
    (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s) :
    (Groupoid.inv f).1 = f.1⁻¹ := by
  rcases f with ⟨w, s₁⟩
  rfl

private theorem weylGroupoid_inv_inr_snd_val {n m : ℕ} {r s : IsoRoot n m}
    (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s) :
    (Groupoid.inv f).2.val = f.2.val := by
  rcases f with ⟨w, s₁⟩
  rfl

private theorem weylGroupoid_inv_inv_inr {n m : ℕ} {r s : IsoRoot n m}
    (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s) :
    Groupoid.inv (Groupoid.inv f) = f := by
  rcases f with ⟨w, ⟨b, hb⟩⟩
  exact sigma_weylHom_eq (inv_inv w) _ _ rfl

end WeylGroupoidDef

section SergeevVeselovActions

universe u

/-- Shift vector $\varepsilon_i + \kappa \delta_j \in \mathbb{k}^{n|m}$ (represented as
`(Pi.single r.row 1, Pi.single r.col (-κ))` because $(a \mid b) = \sum a_i \varepsilon_i
- \sum b_j \delta_j$), producing the Sergeev-Veselov step $a_i \mapsto a_i + 1$,
$b_j \mapsto b_j - \kappa$. -/
def svTIsoRootVec {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (r : IsoRoot n m) :
    SuperVec 𝕜 n m :=
  (Pi.single r.row 1, Pi.single r.col (-κ))

/-- Unfolding of `svTIsoRootVec`. -/
theorem svTIsoRootVec_def {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (r : IsoRoot n m) :
    svTIsoRootVec κ r = (Pi.single r.row 1, Pi.single r.col (-κ)) := by rfl

/-- Hyperplane $\Pi_{\pm\alpha}(\kappa) \subseteq \mathbb{k}^{n|m}$ for the Sergeev-Veselov
action with parameter $\kappa$: $(\Lambda, \alpha) = 0$ for $\alpha \in \Delta_1^+$ and
$(\Lambda, \alpha) = 1 + \kappa$ for $-\alpha$. -/
def svTIsoHyperplane (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) (r : IsoRoot n m) :
    Set (SuperVec 𝕜 n m) :=
  { Λ | superForm Λ (rootVec 𝕜 r.row r.col) = if r.isPos then 0 else 1 + κ }

/-- Unfolding of `svTIsoHyperplane`. -/
theorem svTIsoHyperplane_def (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) (r : IsoRoot n m) :
    svTIsoHyperplane 𝕜 n m κ r =
      { Λ | superForm Λ (rootVec 𝕜 r.row r.col) = if r.isPos then 0 else 1 + κ } := by rfl

/-- Odd reflection map $\rho_{\pm\alpha}(\Lambda)$ at parameter $\kappa$. -/
def svTIsoStep {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (r : IsoRoot n m)
    (Λ : SuperVec 𝕜 n m) : SuperVec 𝕜 n m :=
  if r.isPos then Λ + svTIsoRootVec κ r else Λ - svTIsoRootVec κ r

/-- Unfolding of `svTIsoStep`. -/
theorem svTIsoStep_def {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (r : IsoRoot n m)
    (Λ : SuperVec 𝕜 n m) :
    svTIsoStep κ r Λ = if r.isPos then Λ + svTIsoRootVec κ r else Λ - svTIsoRootVec κ r := by
  rfl

theorem svTIsoStep_mem {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} {κ : 𝕜} {r : IsoRoot n m}
    {Λ : SuperVec 𝕜 n m} (h : Λ ∈ svTIsoHyperplane 𝕜 n m κ r) :
    svTIsoStep κ r Λ ∈ svTIsoHyperplane 𝕜 n m κ r.negate := by
  rcases r with ⟨b, i, j⟩
  cases b <;>
    simp only [svTIsoHyperplane, svTIsoStep, IsoRoot.negate_def, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq, superForm_root_eq, svTIsoRootVec,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply,
      Pi.single_eq_same] at h ⊢
  · have h1 : Λ.1 i - 1 - (Λ.2 j - -κ) = (Λ.1 i - Λ.2 j) - (1 + κ) := by abel
    rw [h1, h]
    abel
  · have h1 : Λ.1 i + 1 - (Λ.2 j + -κ) = (Λ.1 i - Λ.2 j) + (1 + κ) := by abel
    rw [h1, h, zero_add]

@[simp]
theorem svTIsoStep_negate_self {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (r : IsoRoot n m)
    (Λ : SuperVec 𝕜 n m) :
    svTIsoStep κ r.negate (svTIsoStep κ r Λ) = Λ := by
  rcases r with ⟨b, i, j⟩
  cases b <;> ext k <;>
    simp [svTIsoStep, IsoRoot.negate_def, svTIsoRootVec]

theorem weylActVec_mem_svTIsoHyperplane {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    (w : WeylGroup n m) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) :
    weylActVec w Λ ∈ svTIsoHyperplane 𝕜 n m κ (weylActRoot w r) ↔
      Λ ∈ svTIsoHyperplane 𝕜 n m κ r := by
  simp only [svTIsoHyperplane, Set.mem_ofPred_eq, weylActRoot_isPos, superForm_weylActVec_root]

theorem weylActVec_svTIsoStep {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    (w : WeylGroup n m) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) :
    weylActVec w (svTIsoStep κ r Λ) = svTIsoStep κ (weylActRoot w r) (weylActVec w Λ) := by
  have hroot : weylActVec w (svTIsoRootVec κ r) = svTIsoRootVec κ (weylActRoot w r) := by
    classical
    ext k <;> simp only [weylActVec, svTIsoRootVec, weylActRoot, Pi.single_apply]
    · by_cases hk : k = w.1 r.row
      · subst hk
        simp
      · have hne : w.1.symm k ≠ r.row := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hk, hne]
    · by_cases hk : k = w.2 r.col
      · subst hk
        simp
      · have hne : w.2.symm k ≠ r.col := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hk, hne]
  rcases r with ⟨b, i, j⟩
  cases b <;> simp only [svTIsoStep, weylActRoot_isPos, Bool.false_eq_true, ↓reduceIte,
    weylActVec_add, weylActVec_sub, hroot]

/-- Sergeev-Veselov groupoid action of $\mathfrak{T}_{\mathrm{iso}}$ on $\mathbb{k}^{n|m}$ at
parameter $\kappa \in \mathbb{k}$. -/
def svTIsoAction (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) :
    SymmGroupoidAction (IsoRoot n m) (SuperVec 𝕜 n m) where
  obj r := ⟨svTIsoHyperplane 𝕜 n m κ r⟩
  map {r s} f :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨if f.val then svTIsoStep κ r x.val else x.val, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact x.property
              · exact svTIsoStep_mem x.property⟩
          invFun := fun y ↦
            ⟨if f.val then svTIsoStep κ s y.val else y.val, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact y.property
              · simpa [IsoRoot.negate_negate] using svTIsoStep_mem y.property⟩
          left_inv := fun x ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · exact svTIsoStep_negate_self κ r x.val
          right_inv := fun y ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · simpa [IsoRoot.negate_negate] using svTIsoStep_negate_self κ r.negate y.val } }
  map_id r := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id, symmHomApply_def]
    simp [isoRoot_id_val]
  map_comp {r s t} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases f with ⟨b₁, rfl⟩
    rcases g with ⟨b₂, rfl⟩
    cases b₁ <;> cases b₂ <;> simp [isoRoot_comp_val]

@[simp, grind =]
theorem svTIsoAction_obj (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) (r : IsoRoot n m) :
    ((svTIsoAction 𝕜 n m κ).obj r).carrier = svTIsoHyperplane 𝕜 n m κ r := by rfl

@[simp, grind =]
theorem svTIsoAction_map_apply (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜)
    {r s : IsoRoot n m} (f : r ⟶ s) (x : ↥((svTIsoAction 𝕜 n m κ).obj r).carrier) :
    (symmHomApply ((svTIsoAction 𝕜 n m κ).map f) x).val =
      if f.val then svTIsoStep κ r x.val else x.val := by
  rw [symmHomApply_def]
  rfl

private def svWeylMapFn {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (Λ : SuperVec 𝕜 n m) : SuperVec 𝕜 n m :=
  if f.2.val then svTIsoStep κ (weylActRoot f.1 r) (weylActVec f.1 Λ)
  else weylActVec f.1 Λ

private theorem svWeylMapFn_mem {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} {κ : 𝕜}
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    {Λ : SuperVec 𝕜 n m} (hΛ : Λ ∈ svTIsoHyperplane 𝕜 n m κ r) :
    svWeylMapFn κ f Λ ∈ svTIsoHyperplane 𝕜 n m κ s := by
  rcases f with ⟨w, ⟨b, hb⟩⟩
  have hw : weylActVec w Λ ∈ svTIsoHyperplane 𝕜 n m κ (weylActRoot w r) :=
    (weylActVec_mem_svTIsoHyperplane κ w r Λ).mpr hΛ
  cases b <;> simp only [svWeylMapFn, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · rwa [← hb]
  · rw [← hb]
    exact svTIsoStep_mem hw

private theorem svWeylMapFn_inv_apply {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (Λ : SuperVec 𝕜 n m) :
    svWeylMapFn κ (Groupoid.inv f) (svWeylMapFn κ f Λ) = Λ := by
  have hinv_w : (Groupoid.inv f).1 = f.1⁻¹ := weylGroupoid_inv_inr_fst f
  have hinv_b : (Groupoid.inv f).2.val = f.2.val := weylGroupoid_inv_inr_snd_val f
  rcases f with ⟨w, ⟨b, hb⟩⟩
  cases b
  · simp only [svWeylMapFn, hinv_w, hinv_b, Bool.false_eq_true, ↓reduceIte, ← weylActVec_mul,
      inv_mul_cancel, weylActVec_one]
  · simp only [↓reduceIte] at hb
    simp only [svWeylMapFn, hinv_w, hinv_b, ↓reduceIte, ← weylActVec_svTIsoStep, ← weylActVec_mul,
      inv_mul_cancel, weylActVec_one]
    rw [← hb, weylActRoot_negate, ← weylActRoot_mul, inv_mul_cancel, weylActRoot_one,
      svTIsoStep_negate_self]

/-- Sergeev-Veselov action of the full Weyl groupoid
$\mathfrak{W} = W \amalg (W \ltimes \mathfrak{T}_{\mathrm{iso}})$ on $\mathbb{k}^{n|m}$ at
parameter $\kappa \in \mathbb{k}$. -/
def svWeylAction (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) :
    SymmGroupoidAction (WeylGroupoidObj n m) (SuperVec 𝕜 n m) where
  obj
    | Sum.inl _ => ⟨Set.univ⟩
    | Sum.inr r => ⟨svTIsoHyperplane 𝕜 n m κ r⟩
  map {X Y} f :=
    match X, Y, f with
    | Sum.inl _, Sum.inl _, w =>
      { toEquiv :=
          { toFun := fun x ↦ ⟨weylActVec (w : WeylGroup n m) x.val, Set.mem_univ _⟩
            invFun := fun y ↦ ⟨weylActVec (w : WeylGroup n m)⁻¹ y.val, Set.mem_univ _⟩
            left_inv := fun x ↦ by
              apply Subtype.ext
              simp [← weylActVec_mul]
            right_inv := fun y ↦ by
              apply Subtype.ext
              simp [← weylActVec_mul] } }
    | Sum.inl _, Sum.inr _, f => PEmpty.elim f
    | Sum.inr _, Sum.inl _, f => PEmpty.elim f
    | Sum.inr r, Sum.inr s, f =>
      { toEquiv :=
          { toFun := fun x ↦ ⟨svWeylMapFn κ f x.val, svWeylMapFn_mem f x.property⟩
            invFun := fun y ↦ ⟨svWeylMapFn κ (Groupoid.inv f) y.val,
              svWeylMapFn_mem (Groupoid.inv f) y.property⟩
            left_inv := fun x ↦ Subtype.ext (svWeylMapFn_inv_apply κ f x.val)
            right_inv := fun y ↦ by
              apply Subtype.ext
              have hinv := svWeylMapFn_inv_apply κ (Groupoid.inv f) y.val
              rwa [weylGroupoid_inv_inv_inr f] at hinv } }
  map_id X := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id]
    rcases X with ⟨⟩ | r
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      rfl
  map_comp {X Y Z} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> rcases Z with ⟨⟩ | t <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      exact weylActVec_mul (g : WeylGroup n m) (f : WeylGroup n m) x.val
    · have hfst : (f ≫ g).1 = g.1 * f.1 := weylGroupoid_comp_inr_fst f g
      have hsnd : (f ≫ g).2.val = (f.2.val ^^ g.2.val) := weylGroupoid_comp_inr_snd_val f g
      rcases f with ⟨w₁, ⟨b₁, hb₁⟩⟩
      rcases g with ⟨w₂, ⟨b₂, hb₂⟩⟩
      simp only [symmHomApply_mk, Equiv.coe_fn_mk, svWeylMapFn, hfst, hsnd]
      cases b₁ <;> cases b₂
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb₁
        simp [hb₁]
      · simp [weylActVec_svTIsoStep]
      · simp only [↓reduceIte] at hb₁
        simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
        rw [weylActVec_svTIsoStep, ← hb₁, weylActRoot_negate, svTIsoStep_negate_self,
          ← weylActVec_mul]

@[simp, grind =]
theorem svWeylAction_obj_inl (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) :
    ((svWeylAction 𝕜 n m κ).obj (Sum.inl ())).carrier = Set.univ := by rfl

@[simp, grind =]
theorem svWeylAction_obj_inr (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜) (r : IsoRoot n m) :
    ((svWeylAction 𝕜 n m κ).obj (Sum.inr r)).carrier = svTIsoHyperplane 𝕜 n m κ r := by rfl

@[simp, grind =]
theorem svWeylAction_map_inl_apply (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜)
    (w : (Sum.inl () : WeylGroupoidObj n m) ⟶ Sum.inl ())
    (x : ↥((svWeylAction 𝕜 n m κ).obj (Sum.inl ())).carrier) :
    (symmHomApply ((svWeylAction 𝕜 n m κ).map w) x).val = weylActVec (w : WeylGroup n m) x.val := by
  rw [symmHomApply_def]
  rfl

@[simp, grind =]
theorem svWeylAction_map_inr_apply (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (κ : 𝕜)
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (x : ↥((svWeylAction 𝕜 n m κ).obj (Sum.inr r)).carrier) :
    (symmHomApply ((svWeylAction 𝕜 n m κ).map f) x).val =
      if f.2.val then svTIsoStep κ (weylActRoot f.1 r) (weylActVec f.1 x.val)
      else weylActVec f.1 x.val := by
  rw [symmHomApply_def]
  rfl

/-- Exact $W$-decomposition of any $\mathfrak{W}$-orbit under `svWeylAction`:
$\mathcal{O}_{\mathfrak{W}}(\Lambda) = \bigcup_{w \in W} w(\mathcal{O}_{\mathfrak{T}}(\Lambda))$.
-/
theorem orbitSet_svWeylAction (𝕜 : Type u) [Ring 𝕜] {n m : ℕ} (κ : 𝕜) (Λ : SuperVec 𝕜 n m) :
    orbitSet (svWeylAction 𝕜 n m κ) Λ =
      ⋃ w : WeylGroup n m, (weylActVec w) '' orbitSet (svTIsoAction 𝕜 n m κ) Λ := by
  ext y
  simp only [mem_orbitSet_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hy
    rw [orbitRel_def] at hy
    induction hy with
    | refl => exact ⟨1, Λ, orbitRel_refl _ _, weylActVec_one Λ⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨w₀, Λ₀, hΛ₀, rfl⟩
      rw [cayleyDigraph_adj] at huv
      rcases huv with ⟨X, Y, f, hu, huv⟩
      rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
      · let w : WeylGroup n m := f
        have hv : v = weylActVec (w * w₀) Λ₀ := by
          rw [← huv, svWeylAction_map_inl_apply, weylActVec_mul]
        exact ⟨w * w₀, Λ₀, hΛ₀, hv.symm⟩
      · rcases f with ⟨w, ⟨b, hb⟩⟩
        cases b
        · have hv : v = weylActVec (w * w₀) Λ₀ := by
            rw [← huv, svWeylAction_map_inr_apply]
            simp [weylActVec_mul]
          exact ⟨w * w₀, Λ₀, hΛ₀, hv.symm⟩
        · let r₀ := weylActRoot w₀⁻¹ r
          have hu' : weylActVec w₀ Λ₀ ∈ svTIsoHyperplane 𝕜 n m κ r := hu
          have hΛ₀_hyp : Λ₀ ∈ svTIsoHyperplane 𝕜 n m κ r₀ := by
            have := (weylActVec_mem_svTIsoHyperplane κ w₀⁻¹ r (weylActVec w₀ Λ₀)).mpr hu'
            simpa [← weylActVec_mul, r₀] using this
          refine ⟨w * w₀, svTIsoStep κ r₀ Λ₀,
            orbitRel_trans (svTIsoAction 𝕜 n m κ) hΛ₀
              ((orbitRel_def _ _ _).mpr (Relation.ReflTransGen.single
                ((cayleyDigraph_adj _ _ _).mpr
                  ⟨r₀, r₀.negate, rhoMor r₀, hΛ₀_hyp, by simp [rhoMor]⟩))), ?_⟩
          rw [← huv, svWeylAction_map_inr_apply]
          simp only [↓reduceIte, weylActVec_svTIsoStep, ← weylActVec_mul]
          have hwr : weylActRoot (w * w₀) r₀ = weylActRoot w r := by
            simp [r₀, mul_assoc, ← weylActRoot_mul]
          rw [hwr]
  · rintro ⟨w, Λ', hΛ', rfl⟩
    have hLift : OrbitRel (svWeylAction 𝕜 n m κ) Λ Λ' := by
      rw [orbitRel_def] at hΛ'
      induction hΛ' with
      | refl => exact orbitRel_refl _ _
      | @tail u v _ huv ih =>
        rw [cayleyDigraph_adj] at huv
        rcases huv with ⟨r, s, g, hu, rfl⟩
        have hg : weylActRoot (1 : WeylGroup n m) r = r := weylActRoot_one r
        refine orbitRel_trans _ ih ?_
        rw [orbitRel_def]
        refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
          ⟨Sum.inr r, Sum.inr s, ⟨1, ⟨g.val, hg.symm ▸ g.property⟩⟩, hu, ?_⟩)
        simp only [svWeylAction_map_inr_apply, svTIsoAction_map_apply, weylActRoot_one,
          weylActVec_one]
    have hWeyl : OrbitRel (svWeylAction 𝕜 n m κ) Λ' (weylActVec w Λ') := by
      rw [orbitRel_def]
      exact Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
        ⟨Sum.inl (), Sum.inl (), (w : (Sum.inl () : WeylGroupoidObj n m) ⟶ Sum.inl ()),
          Set.mem_univ _, by simp⟩)
    exact orbitRel_trans _ hLift hWeyl

/-- Under `svWeylAction 𝕜 n m κ`, the $\mathfrak{W}$-orbit of `Λ` is finite if and only if its
$\mathfrak{T}_{\mathrm{iso}}$-orbit is finite. -/
theorem svWeylAction_orbit_finite_iff (𝕜 : Type u) [Ring 𝕜] {n m : ℕ} (κ : 𝕜)
    (Λ : SuperVec 𝕜 n m) :
    (orbitSet (svWeylAction 𝕜 n m κ) Λ).Finite ↔
      (orbitSet (svTIsoAction 𝕜 n m κ) Λ).Finite := by
  rw [orbitSet_svWeylAction]
  constructor
  · intro h
    have h1 : ((weylActVec (1 : WeylGroup n m)) '' orbitSet (svTIsoAction 𝕜 n m κ) Λ).Finite :=
      h.subset (Set.subset_iUnion (fun w ↦ (weylActVec w) '' orbitSet (svTIsoAction 𝕜 n m κ) Λ) 1)
    simpa [weylActVec_one] using h1
  · intro h
    exact Set.finite_iUnion (fun w ↦ h.image (weylActVec w))

/-- Scaled root shift vector $q \varepsilon_i - p \delta_j$ for $(p, q) \in \mathbb{k}^2$. -/
def svScaledRootVec {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜) (r : IsoRoot n m) :
    SuperVec 𝕜 n m :=
  (Pi.single r.row q, Pi.single r.col p)

/-- Unfolding of `svScaledRootVec`. -/
theorem svScaledRootVec_def {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜) (r : IsoRoot n m) :
    svScaledRootVec p q r = (Pi.single r.row q, Pi.single r.col p) := by rfl

/-- Scaled hyperplane $\Pi_{\pm\alpha}^{p, q}$: $(\Lambda, \alpha) = 0$ for $\alpha \in \Delta_1^+$
and $(\Lambda, \alpha) = q - p$ for $-\alpha$. -/
def svScaledHyperplane (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) (r : IsoRoot n m) :
    Set (SuperVec 𝕜 n m) :=
  { Λ | superForm Λ (rootVec 𝕜 r.row r.col) = if r.isPos then 0 else q - p }

/-- Unfolding of `svScaledHyperplane`. -/
theorem svScaledHyperplane_def (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) (r : IsoRoot n m) :
    svScaledHyperplane 𝕜 n m p q r =
      { Λ | superForm Λ (rootVec 𝕜 r.row r.col) = if r.isPos then 0 else q - p } := by rfl

/-- Scaled hyperplane reflection step $\tau_{\pm\alpha}^{p, q}(\Lambda)$. -/
def svScaledStep {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜) (r : IsoRoot n m)
    (Λ : SuperVec 𝕜 n m) : SuperVec 𝕜 n m :=
  if r.isPos then Λ + svScaledRootVec p q r else Λ - svScaledRootVec p q r

/-- Unfolding of `svScaledStep`. -/
theorem svScaledStep_def {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜) (r : IsoRoot n m)
    (Λ : SuperVec 𝕜 n m) :
    svScaledStep p q r Λ =
      if r.isPos then Λ + svScaledRootVec p q r else Λ - svScaledRootVec p q r := by rfl

theorem svScaledStep_mem {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} {p q : 𝕜} {r : IsoRoot n m}
    {Λ : SuperVec 𝕜 n m} (h : Λ ∈ svScaledHyperplane 𝕜 n m p q r) :
    svScaledStep p q r Λ ∈ svScaledHyperplane 𝕜 n m p q r.negate := by
  rcases r with ⟨b, i, j⟩
  cases b <;>
    simp only [svScaledHyperplane, svScaledStep, IsoRoot.negate_def, Bool.not_true, Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, Set.mem_ofPred_eq, superForm_root_eq, svScaledRootVec,
      Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply,
      Pi.single_eq_same] at h ⊢
  · have h1 : Λ.1 i - q - (Λ.2 j - p) = (Λ.1 i - Λ.2 j) - (q - p) := by abel
    rw [h1, h]
    abel
  · have h1 : Λ.1 i + q - (Λ.2 j + p) = (Λ.1 i - Λ.2 j) + (q - p) := by abel
    rw [h1, h, zero_add]

@[simp]
theorem svScaledStep_negate_self {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜) (r : IsoRoot n m)
    (Λ : SuperVec 𝕜 n m) :
    svScaledStep p q r.negate (svScaledStep p q r Λ) = Λ := by
  rcases r with ⟨b, i, j⟩
  cases b <;> ext k <;>
    simp [svScaledStep, IsoRoot.negate_def, svScaledRootVec]

theorem weylActVec_mem_svScaledHyperplane {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜)
    (w : WeylGroup n m) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) :
    weylActVec w Λ ∈ svScaledHyperplane 𝕜 n m p q (weylActRoot w r) ↔
      Λ ∈ svScaledHyperplane 𝕜 n m p q r := by
  simp only [svScaledHyperplane, Set.mem_ofPred_eq, weylActRoot_isPos, superForm_weylActVec_root]

theorem weylActVec_svScaledStep {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜)
    (w : WeylGroup n m) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) :
    weylActVec w (svScaledStep p q r Λ) = svScaledStep p q (weylActRoot w r) (weylActVec w Λ) := by
  have hroot : weylActVec w (svScaledRootVec p q r) = svScaledRootVec p q (weylActRoot w r) := by
    classical
    ext k <;> simp only [weylActVec, svScaledRootVec, weylActRoot, Pi.single_apply]
    · by_cases hk : k = w.1 r.row
      · subst hk
        simp
      · have hne : w.1.symm k ≠ r.row := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hk, hne]
    · by_cases hk : k = w.2 r.col
      · subst hk
        simp
      · have hne : w.2.symm k ≠ r.col := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hk, hne]
  rcases r with ⟨b, i, j⟩
  cases b <;> simp only [svScaledStep, weylActRoot_isPos, Bool.false_eq_true, ↓reduceIte,
    weylActVec_add, weylActVec_sub, hroot]

/-- Scaled Sergeev-Veselov groupoid action $SV^{p, q} : \mathfrak{T}_{\mathrm{iso}} \to
\mathcal{S}(\mathbb{k}^{n|m})$ over an arbitrary ring `𝕜 : Type u`. -/
def svScaledAction (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) :
    SymmGroupoidAction (IsoRoot n m) (SuperVec 𝕜 n m) where
  obj r := ⟨svScaledHyperplane 𝕜 n m p q r⟩
  map {r s} f :=
    { toEquiv :=
        { toFun := fun x ↦
            ⟨if f.val then svScaledStep p q r x.val else x.val, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact x.property
              · exact svScaledStep_mem x.property⟩
          invFun := fun y ↦
            ⟨if f.val then svScaledStep p q s y.val else y.val, by
              rcases f with ⟨b, rfl⟩
              cases b
              · exact y.property
              · simpa [IsoRoot.negate_negate] using svScaledStep_mem y.property⟩
          left_inv := fun x ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · exact svScaledStep_negate_self p q r x.val
          right_inv := fun y ↦ by
            apply Subtype.ext
            rcases f with ⟨b, rfl⟩
            cases b
            · rfl
            · simpa [IsoRoot.negate_negate] using svScaledStep_negate_self p q r.negate y.val } }
  map_id r := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id, symmHomApply_def]
    simp [isoRoot_id_val]
  map_comp {r s t} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases f with ⟨b₁, rfl⟩
    rcases g with ⟨b₂, rfl⟩
    cases b₁ <;> cases b₂ <;> simp [isoRoot_comp_val]

@[simp, grind =]
theorem svScaledAction_obj (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) (r : IsoRoot n m) :
    ((svScaledAction 𝕜 n m p q).obj r).carrier = svScaledHyperplane 𝕜 n m p q r := by rfl

@[simp, grind =]
theorem svScaledAction_map_apply (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜)
    {r s : IsoRoot n m} (f : r ⟶ s) (x : ↥((svScaledAction 𝕜 n m p q).obj r).carrier) :
    (symmHomApply ((svScaledAction 𝕜 n m p q).map f) x).val =
      if f.val then svScaledStep p q r x.val else x.val := by
  rw [symmHomApply_def]
  rfl

private def svScaledWeylMapFn {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜)
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (Λ : SuperVec 𝕜 n m) : SuperVec 𝕜 n m :=
  if f.2.val then svScaledStep p q (weylActRoot f.1 r) (weylActVec f.1 Λ)
  else weylActVec f.1 Λ

private theorem svScaledWeylMapFn_mem {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} {p q : 𝕜}
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    {Λ : SuperVec 𝕜 n m} (hΛ : Λ ∈ svScaledHyperplane 𝕜 n m p q r) :
    svScaledWeylMapFn p q f Λ ∈ svScaledHyperplane 𝕜 n m p q s := by
  rcases f with ⟨w, ⟨b, hb⟩⟩
  have hw : weylActVec w Λ ∈ svScaledHyperplane 𝕜 n m p q (weylActRoot w r) :=
    (weylActVec_mem_svScaledHyperplane p q w r Λ).mpr hΛ
  cases b <;> simp only [svScaledWeylMapFn, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · rwa [← hb]
  · rw [← hb]
    exact svScaledStep_mem hw

private theorem svScaledWeylMapFn_inv_apply {𝕜 : Type u} [Ring 𝕜] {n m : ℕ} (p q : 𝕜)
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (Λ : SuperVec 𝕜 n m) :
    svScaledWeylMapFn p q (Groupoid.inv f) (svScaledWeylMapFn p q f Λ) = Λ := by
  have hinv_w : (Groupoid.inv f).1 = f.1⁻¹ := weylGroupoid_inv_inr_fst f
  have hinv_b : (Groupoid.inv f).2.val = f.2.val := weylGroupoid_inv_inr_snd_val f
  rcases f with ⟨w, ⟨b, hb⟩⟩
  cases b
  · simp only [svScaledWeylMapFn, hinv_w, hinv_b, Bool.false_eq_true, ↓reduceIte, ← weylActVec_mul,
      inv_mul_cancel, weylActVec_one]
  · simp only [↓reduceIte] at hb
    simp only [svScaledWeylMapFn, hinv_w, hinv_b, ↓reduceIte, ← weylActVec_svScaledStep,
      ← weylActVec_mul, inv_mul_cancel, weylActVec_one]
    rw [← hb, weylActRoot_negate, ← weylActRoot_mul, inv_mul_cancel, weylActRoot_one,
      svScaledStep_negate_self]

/-- Scaled Sergeev-Veselov action of the full Weyl groupoid $\mathfrak{W}$ on
$\mathbb{k}^{n|m}$. -/
def svScaledWeylAction (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) :
    SymmGroupoidAction (WeylGroupoidObj n m) (SuperVec 𝕜 n m) where
  obj
    | Sum.inl _ => ⟨Set.univ⟩
    | Sum.inr r => ⟨svScaledHyperplane 𝕜 n m p q r⟩
  map {X Y} f :=
    match X, Y, f with
    | Sum.inl _, Sum.inl _, w =>
      { toEquiv :=
          { toFun := fun x ↦ ⟨weylActVec (w : WeylGroup n m) x.val, Set.mem_univ _⟩
            invFun := fun y ↦ ⟨weylActVec (w : WeylGroup n m)⁻¹ y.val, Set.mem_univ _⟩
            left_inv := fun x ↦ by
              apply Subtype.ext
              simp [← weylActVec_mul]
            right_inv := fun y ↦ by
              apply Subtype.ext
              simp [← weylActVec_mul] } }
    | Sum.inl _, Sum.inr _, f => PEmpty.elim f
    | Sum.inr _, Sum.inl _, f => PEmpty.elim f
    | Sum.inr r, Sum.inr s, f =>
      { toEquiv :=
          { toFun := fun x ↦ ⟨svScaledWeylMapFn p q f x.val, svScaledWeylMapFn_mem f x.property⟩
            invFun := fun y ↦ ⟨svScaledWeylMapFn p q (Groupoid.inv f) y.val,
              svScaledWeylMapFn_mem (Groupoid.inv f) y.property⟩
            left_inv := fun x ↦ Subtype.ext (svScaledWeylMapFn_inv_apply p q f x.val)
            right_inv := fun y ↦ by
              apply Subtype.ext
              have hinv := svScaledWeylMapFn_inv_apply p q (Groupoid.inv f) y.val
              rwa [weylGroupoid_inv_inv_inr f] at hinv } }
  map_id X := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_id]
    rcases X with ⟨⟩ | r
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      rfl
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      rfl
  map_comp {X Y Z} f g := by
    apply symmHom_ext
    intro x
    apply Subtype.ext
    rw [symmHomApply_comp]
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> rcases Z with ⟨⟩ | t <;>
      try first | exact PEmpty.elim f | exact PEmpty.elim g
    · simp only [symmHomApply_mk, Equiv.coe_fn_mk]
      exact weylActVec_mul (g : WeylGroup n m) (f : WeylGroup n m) x.val
    · have hfst : (f ≫ g).1 = g.1 * f.1 := weylGroupoid_comp_inr_fst f g
      have hsnd : (f ≫ g).2.val = (f.2.val ^^ g.2.val) := weylGroupoid_comp_inr_snd_val f g
      rcases f with ⟨w₁, ⟨b₁, hb₁⟩⟩
      rcases g with ⟨w₂, ⟨b₂, hb₂⟩⟩
      simp only [symmHomApply_mk, Equiv.coe_fn_mk, svScaledWeylMapFn, hfst, hsnd]
      cases b₁ <;> cases b₂
      · simp
      · simp only [Bool.false_eq_true, ↓reduceIte] at hb₁
        simp [hb₁]
      · simp [weylActVec_svScaledStep]
      · simp only [↓reduceIte] at hb₁
        simp only [Bool.xor_self, Bool.false_eq_true, ↓reduceIte]
        rw [weylActVec_svScaledStep, ← hb₁, weylActRoot_negate, svScaledStep_negate_self,
          ← weylActVec_mul]

@[simp, grind =]
theorem svScaledWeylAction_obj_inl (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) :
    ((svScaledWeylAction 𝕜 n m p q).obj (Sum.inl ())).carrier = Set.univ := by rfl

@[simp, grind =]
theorem svScaledWeylAction_obj_inr (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜) (r : IsoRoot n m) :
    ((svScaledWeylAction 𝕜 n m p q).obj (Sum.inr r)).carrier = svScaledHyperplane 𝕜 n m p q r := by
  rfl

@[simp, grind =]
theorem svScaledWeylAction_map_inl_apply (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜)
    (w : (Sum.inl () : WeylGroupoidObj n m) ⟶ Sum.inl ())
    (x : ↥((svScaledWeylAction 𝕜 n m p q).obj (Sum.inl ())).carrier) :
    (symmHomApply ((svScaledWeylAction 𝕜 n m p q).map w) x).val =
      weylActVec (w : WeylGroup n m) x.val := by
  rw [symmHomApply_def]
  rfl

@[simp, grind =]
theorem svScaledWeylAction_map_inr_apply (𝕜 : Type u) [Ring 𝕜] (n m : ℕ) (p q : 𝕜)
    {r s : IsoRoot n m} (f : (Sum.inr r : WeylGroupoidObj n m) ⟶ Sum.inr s)
    (x : ↥((svScaledWeylAction 𝕜 n m p q).obj (Sum.inr r)).carrier) :
    (symmHomApply ((svScaledWeylAction 𝕜 n m p q).map f) x).val =
      if f.2.val then svScaledStep p q (weylActRoot f.1 r) (weylActVec f.1 x.val)
      else weylActVec f.1 x.val := by
  rw [symmHomApply_def]
  rfl

/-- Exact $W$-decomposition of any $\mathfrak{W}$-orbit under `svScaledWeylAction`. -/
theorem orbitSet_svScaledWeylAction (𝕜 : Type u) [Ring 𝕜] {n m : ℕ} (p q : 𝕜)
    (Λ : SuperVec 𝕜 n m) :
    orbitSet (svScaledWeylAction 𝕜 n m p q) Λ =
      ⋃ w : WeylGroup n m, (weylActVec w) '' orbitSet (svScaledAction 𝕜 n m p q) Λ := by
  ext y
  simp only [mem_orbitSet_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hy
    rw [orbitRel_def] at hy
    induction hy with
    | refl => exact ⟨1, Λ, orbitRel_refl _ _, weylActVec_one Λ⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨w₀, Λ₀, hΛ₀, rfl⟩
      rw [cayleyDigraph_adj] at huv
      rcases huv with ⟨X, Y, f, hu, huv⟩
      rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
      · let w : WeylGroup n m := f
        have hv : v = weylActVec (w * w₀) Λ₀ := by
          rw [← huv, svScaledWeylAction_map_inl_apply, weylActVec_mul]
        exact ⟨w * w₀, Λ₀, hΛ₀, hv.symm⟩
      · rcases f with ⟨w, ⟨b, hb⟩⟩
        cases b
        · have hv : v = weylActVec (w * w₀) Λ₀ := by
            rw [← huv, svScaledWeylAction_map_inr_apply]
            simp [weylActVec_mul]
          exact ⟨w * w₀, Λ₀, hΛ₀, hv.symm⟩
        · let r₀ := weylActRoot w₀⁻¹ r
          have hu' : weylActVec w₀ Λ₀ ∈ svScaledHyperplane 𝕜 n m p q r := hu
          have hΛ₀_hyp : Λ₀ ∈ svScaledHyperplane 𝕜 n m p q r₀ := by
            have := (weylActVec_mem_svScaledHyperplane p q w₀⁻¹ r (weylActVec w₀ Λ₀)).mpr hu'
            simpa [← weylActVec_mul, r₀] using this
          refine ⟨w * w₀, svScaledStep p q r₀ Λ₀,
            orbitRel_trans (svScaledAction 𝕜 n m p q) hΛ₀
              ((orbitRel_def _ _ _).mpr (Relation.ReflTransGen.single
                ((cayleyDigraph_adj _ _ _).mpr
                  ⟨r₀, r₀.negate, rhoMor r₀, hΛ₀_hyp, by simp [rhoMor]⟩))), ?_⟩
          rw [← huv, svScaledWeylAction_map_inr_apply]
          simp only [↓reduceIte, weylActVec_svScaledStep, ← weylActVec_mul]
          have hwr : weylActRoot (w * w₀) r₀ = weylActRoot w r := by
            simp [r₀, mul_assoc, ← weylActRoot_mul]
          rw [hwr]
  · rintro ⟨w, Λ', hΛ', rfl⟩
    have hLift : OrbitRel (svScaledWeylAction 𝕜 n m p q) Λ Λ' := by
      rw [orbitRel_def] at hΛ'
      induction hΛ' with
      | refl => exact orbitRel_refl _ _
      | @tail u v _ huv ih =>
        rw [cayleyDigraph_adj] at huv
        rcases huv with ⟨r, s, g, hu, rfl⟩
        have hg : weylActRoot (1 : WeylGroup n m) r = r := weylActRoot_one r
        refine orbitRel_trans _ ih ?_
        rw [orbitRel_def]
        refine Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
          ⟨Sum.inr r, Sum.inr s, ⟨1, ⟨g.val, hg.symm ▸ g.property⟩⟩, hu, ?_⟩)
        simp only [svScaledWeylAction_map_inr_apply, svScaledAction_map_apply, weylActRoot_one,
          weylActVec_one]
    have hWeyl : OrbitRel (svScaledWeylAction 𝕜 n m p q) Λ' (weylActVec w Λ') := by
      rw [orbitRel_def]
      exact Relation.ReflTransGen.single ((cayleyDigraph_adj _ _ _).mpr
        ⟨Sum.inl (), Sum.inl (), (w : (Sum.inl () : WeylGroupoidObj n m) ⟶ Sum.inl ()),
          Set.mem_univ _, by simp⟩)
    exact orbitRel_trans _ hLift hWeyl

/-- Under `svScaledWeylAction 𝕜 n m p q`, the $\mathfrak{W}$-orbit of `Λ` is finite if and only
if its $\mathfrak{T}_{\mathrm{iso}}$-orbit is finite. -/
theorem svScaledWeylAction_orbit_finite_iff (𝕜 : Type u) [Ring 𝕜] {n m : ℕ} (p q : 𝕜)
    (Λ : SuperVec 𝕜 n m) :
    (orbitSet (svScaledWeylAction 𝕜 n m p q) Λ).Finite ↔
      (orbitSet (svScaledAction 𝕜 n m p q) Λ).Finite := by
  rw [orbitSet_svScaledWeylAction]
  constructor
  · intro h
    have h1 : ((weylActVec (1 : WeylGroup n m)) '' orbitSet (svScaledAction 𝕜 n m p q) Λ).Finite :=
      h.subset
        (Set.subset_iUnion (fun w ↦ (weylActVec w) '' orbitSet (svScaledAction 𝕜 n m p q) Λ) 1)
    simpa [weylActVec_one] using h1
  · intro h
    exact Set.finite_iUnion (fun w ↦ h.image (weylActVec w))

/-- Rescaling bijection $\Lambda \mapsto q \Lambda$ on `SuperVec 𝕜 n m` for an invertible scalar
$q \neq 0$ in a field `𝕜 : Type u`. -/
def superVecScaleEquiv (𝕜 : Type u) [Field 𝕜] {n m : ℕ} {q : 𝕜} (hq : q ≠ 0) :
    SuperVec 𝕜 n m ≃ SuperVec 𝕜 n m where
  toFun Λ := (fun i ↦ q * Λ.1 i, fun j ↦ q * Λ.2 j)
  invFun Λ := (fun i ↦ Λ.1 i / q, fun j ↦ Λ.2 j / q)
  left_inv Λ := by
    ext i <;> simp [mul_div_cancel_left₀ _ hq]
  right_inv Λ := by
    ext i <;> simp [mul_div_cancel₀ _ hq]

@[simp, grind =]
theorem superVecScaleEquiv_apply (𝕜 : Type u) [Field 𝕜] {n m : ℕ} {q : 𝕜} (hq : q ≠ 0)
    (Λ : SuperVec 𝕜 n m) :
    superVecScaleEquiv 𝕜 hq Λ = (fun i ↦ q * Λ.1 i, fun j ↦ q * Λ.2 j) := by rfl

private theorem superVecScaleEquiv_mem_svScaledHyperplane {𝕜 : Type u} [Field 𝕜] {n m : ℕ}
    (p : 𝕜) {q : 𝕜} (hq : q ≠ 0) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) :
    superVecScaleEquiv 𝕜 hq Λ ∈ svScaledHyperplane 𝕜 n m p q r ↔
      Λ ∈ svTIsoHyperplane 𝕜 n m (-(p / q)) r := by
  rcases r with ⟨b, i, j⟩
  cases b
  · simp only [svScaledHyperplane, svTIsoHyperplane, Set.mem_ofPred_eq, superForm_root_eq,
      superVecScaleEquiv_apply, Bool.false_eq_true, ↓reduceIte]
    have hmul : q * Λ.1 i - q * Λ.2 j = q * (Λ.1 i - Λ.2 j) := by ring
    have hrhs : q - p = q * (1 + -(p / q)) := by
      field_simp [hq]
      ring
    rw [hmul, hrhs, mul_right_inj' hq]
  · simp only [svScaledHyperplane, svTIsoHyperplane, Set.mem_ofPred_eq, superForm_root_eq,
      superVecScaleEquiv_apply, ↓reduceIte]
    have hmul : q * Λ.1 i - q * Λ.2 j = q * (Λ.1 i - Λ.2 j) := by ring
    rw [hmul, mul_eq_zero, or_iff_right_iff_imp]
    exact fun h ↦ absurd h hq

private theorem superVecScaleEquiv_svTIsoStep {𝕜 : Type u} [Field 𝕜] {n m : ℕ}
    (p : 𝕜) {q : 𝕜} (hq : q ≠ 0) (r : IsoRoot n m) (Λ : SuperVec 𝕜 n m) :
    superVecScaleEquiv 𝕜 hq (svTIsoStep (-(p / q)) r Λ) =
      svScaledStep p q r (superVecScaleEquiv 𝕜 hq Λ) := by
  rcases r with ⟨b, i, j⟩
  cases b <;> ext k <;>
    simp only [superVecScaleEquiv_apply, svTIsoStep, svScaledStep, svTIsoRootVec, svScaledRootVec,
      Bool.false_eq_true, ↓reduceIte, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Pi.sub_apply, Pi.add_apply]
  · by_cases hk : k = i <;> simp [hk, mul_sub]
  · by_cases hk : k = j <;> simp [hk, mul_sub, mul_div_cancel₀ _ hq]
  · by_cases hk : k = i <;> simp [hk, mul_add]
  · by_cases hk : k = j <;> simp [hk, mul_add, mul_div_cancel₀ _ hq]

private theorem superVecScaleEquiv_weylActVec {𝕜 : Type u} [Field 𝕜] {n m : ℕ}
    {q : 𝕜} (hq : q ≠ 0) (w : WeylGroup n m) (Λ : SuperVec 𝕜 n m) :
    superVecScaleEquiv 𝕜 hq (weylActVec w Λ) = weylActVec w (superVecScaleEquiv 𝕜 hq Λ) := by
  ext k <;> rfl

/-- Rescaling by $q \neq 0$ gives a $\mathfrak{T}_{\mathrm{iso}}$-equivariant bijection from
`svTIsoAction 𝕜 n m (-(p / q))` to `svScaledAction 𝕜 n m p q`. -/
theorem isEquivariantBijection_svTIso_svScaled (𝕜 : Type u) [Field 𝕜] (n m : ℕ)
    (p : 𝕜) {q : 𝕜} (hq : q ≠ 0) :
    IsEquivariantBijection
      (svTIsoAction 𝕜 n m (-(p / q)))
      (svScaledAction 𝕜 n m p q)
      (superVecScaleEquiv 𝕜 hq) where
  map_obj r := by
    ext Λ
    rw [svTIsoAction_obj, svScaledAction_obj, Set.mem_image]
    constructor
    · rintro ⟨Λ₀, hΛ₀, rfl⟩
      exact (superVecScaleEquiv_mem_svScaledHyperplane p hq r Λ₀).mpr hΛ₀
    · intro hΛ
      refine ⟨(superVecScaleEquiv 𝕜 hq).symm Λ, ?_, (superVecScaleEquiv 𝕜 hq).apply_symm_apply Λ⟩
      rw [← superVecScaleEquiv_mem_svScaledHyperplane p hq r,
        (superVecScaleEquiv 𝕜 hq).apply_symm_apply]
      exact hΛ
  map_mor {r s} f Λ hΛ := by
    rcases f with ⟨b, rfl⟩
    cases b
    · simp [svTIsoAction_map_apply, svScaledAction_map_apply]
    · simpa only [svTIsoAction_map_apply, svScaledAction_map_apply, ↓reduceIte] using
        superVecScaleEquiv_svTIsoStep p hq r Λ

/-- Rescaling by $q \neq 0$ gives a $\mathfrak{W}$-equivariant bijection from
`svWeylAction 𝕜 n m (-(p / q))` to `svScaledWeylAction 𝕜 n m p q`. -/
theorem isEquivariantBijection_svTIsoWeyl_svScaledWeyl (𝕜 : Type u) [Field 𝕜] (n m : ℕ)
    (p : 𝕜) {q : 𝕜} (hq : q ≠ 0) :
    IsEquivariantBijection
      (svWeylAction 𝕜 n m (-(p / q)))
      (svScaledWeylAction 𝕜 n m p q)
      (superVecScaleEquiv 𝕜 hq) where
  map_obj X := by
    rcases X with ⟨⟩ | r
    · ext Λ
      rw [svWeylAction_obj_inl, svScaledWeylAction_obj_inl, Set.mem_image]
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦
        ⟨(superVecScaleEquiv 𝕜 hq).symm Λ, Set.mem_univ _,
          (superVecScaleEquiv 𝕜 hq).apply_symm_apply Λ⟩⟩
    · ext Λ
      rw [svWeylAction_obj_inr, svScaledWeylAction_obj_inr, Set.mem_image]
      constructor
      · rintro ⟨Λ₀, hΛ₀, rfl⟩
        exact (superVecScaleEquiv_mem_svScaledHyperplane p hq r Λ₀).mpr hΛ₀
      · intro hΛ
        refine ⟨(superVecScaleEquiv 𝕜 hq).symm Λ, ?_,
          (superVecScaleEquiv 𝕜 hq).apply_symm_apply Λ⟩
        rw [← superVecScaleEquiv_mem_svScaledHyperplane p hq r,
          (superVecScaleEquiv 𝕜 hq).apply_symm_apply]
        exact hΛ
  map_mor {X Y} f Λ hΛ := by
    rcases X with ⟨⟩ | r <;> rcases Y with ⟨⟩ | s <;> try exact PEmpty.elim f
    · rw [svWeylAction_map_inl_apply, svScaledWeylAction_map_inl_apply]
      exact superVecScaleEquiv_weylActVec hq (f : WeylGroup n m) Λ
    · rcases f with ⟨w, ⟨b, hb⟩⟩
      cases b
      · simp only [svWeylAction_map_inr_apply, svScaledWeylAction_map_inr_apply,
          Bool.false_eq_true, ↓reduceIte]
        exact superVecScaleEquiv_weylActVec hq w Λ
      · simp only [svWeylAction_map_inr_apply, svScaledWeylAction_map_inr_apply, ↓reduceIte,
          superVecScaleEquiv_svTIsoStep, superVecScaleEquiv_weylActVec]

end SergeevVeselovActions

end LieSuperalgebra
