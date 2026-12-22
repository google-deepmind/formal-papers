module

public import PaperLib.FieldTheory.Galois.SemilinearGroup.Basic
public import PaperLib.FieldTheory.Galois.SemilinearGroup.IrreducibleEnd
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

import PaperLib.FieldTheory.Galois.SemilinearGroup.CyclicIterate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Linear Singer Cycles and Their Frobenius Normalizers

This module models the linear Singer cycle $\mathrm{Sin}_n(F) \le \mathrm{GL}_F(L)$ and its
Frobenius normalizer $\mathrm{Sin}_n(F) \rtimes \langle \varphi \rangle$ directly on a finite field
extension $L / F$ of degree $n = [L : F]$, together with basis transport to $\mathrm{GL}_n(F)$.

## Main declarations

- `SingerCycle.mulLeftLinearEquiv`, `SingerCycle.linearSinger`, `SingerCycle.linearSingerMulEquiv`,
  `SingerCycle.range_lmul_eq_zero_union_linearSinger`: linear Singer cycle and field closure.
- `SingerCycle.frobeniusLinearEquiv`, `SingerCycle.linearSingerNormalizer`,
  `SingerCycle.linearSingerNormalizerMulEquiv`, `SingerCycle.mem_linearSingerNormalizer_iff`,
  `SingerCycle.natCard_linearSinger`, `SingerCycle.natCard_linearSingerNormalizer`: Frobenius
  automorphism, normalizer subgroup, semidirect-product isomorphism, and cardinalities.
- `SingerCycle.scalarLinearEquivSubgroup`, `SingerCycle.scalarLinearEquivSubgroup_eq_center`,
  `SingerCycle.linearEquivToGL`, `SingerCycle.linearSingerMatrix`,
  `SingerCycle.linearSingerNormalizerMatrix`, `SingerCycle.scalarGLSubgroup`: scalar center and
  basis transport to $\mathrm{GL}_n(F)$.
- `SingerCycle.exists_pow_sub_one_dvd_of_prime_order`,
  `SingerCycle.finrank_fixedSubmodule_eq_zero_or_div`,
  `SingerCycle.natCard_conj_inter_linearSingerNormalizer_le`: prime-order normal form, fixed-point
  dimension dichotomy, and coprime conjugacy intersection bound.
- `SingerCycle.isReducible_mulLeft_iff_adjoin_lt_top`,
  `SingerCycle.mem_scalar_of_exists_finrank_one_invt`,
  `SingerCycle.mem_scalar_of_isReducible_of_prime`,
  `SingerCycle.exists_reducible_nonscalar_linearSinger_four_two`: sharp reducibility-to-scalar
  theory and composite-degree counterexample.
-/

@[expose] public section

namespace SingerCycle

section BasicLinearSinger

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L]

/-- Left multiplication by a unit $a \in L^\times$ as an $F$-linear automorphism of $L$. -/
def mulLeftLinearEquiv : Lˣ →* (L ≃ₗ[F] L) where
  toFun a :=
    { toFun := fun x ↦ (a : L) * x, invFun := fun y ↦ (a⁻¹ : Lˣ) * y
      left_inv := fun x ↦ by simp, right_inv := fun y ↦ by simp
      map_add' := fun x y ↦ mul_add (a : L) x y
      map_smul' := fun c x ↦ by rw [RingHom.id_apply, mul_smul_comm] }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]

/-- Definitional underlying function of `SingerCycle.mulLeftLinearEquiv`. -/
lemma mulLeftLinearEquiv_def (a : Lˣ) :
    (mulLeftLinearEquiv F a : L → L) = fun x ↦ (a : L) * x := rfl

@[simp, grind =] theorem mulLeftLinearEquiv_apply (a : Lˣ) (x : L) :
    mulLeftLinearEquiv F a x = (a : L) * x := rfl

@[simp, grind =] theorem mulLeftLinearEquiv_symm_apply (a : Lˣ) (y : L) :
    (mulLeftLinearEquiv F a).symm y = (a⁻¹ : Lˣ) * y := rfl

@[simp, grind =] theorem toLinearMap_mulLeftLinearEquiv (a : Lˣ) :
    (mulLeftLinearEquiv F a).toLinearMap = Algebra.lmul F L (a : L) := by ext x; rfl

@[simp, grind =] theorem toIntLinearEquiv_mulLeftLinearEquiv (a : Lˣ) :
    (mulLeftLinearEquiv F a).toAddEquiv.toIntLinearEquiv =
      PaperLib.SemilinearGroup.semilinearMulHom L a := by
  ext x; simp

/-- The left-multiplication homomorphism `SingerCycle.mulLeftLinearEquiv` is injective. -/
theorem mulLeftLinearEquiv_injective : Function.Injective (mulLeftLinearEquiv F (L := L)) :=
  fun _ _ h ↦ Units.ext (by simpa using DFunLike.congr_fun h 1)

variable (L)

/-- The linear Singer cycle subgroup $\mathrm{Sin}(L/F) \le (L \simeq_F L)$. -/
def linearSinger : Subgroup (L ≃ₗ[F] L) := (mulLeftLinearEquiv F).range

/-- Definitional unfolding of `SingerCycle.linearSinger`. -/
lemma linearSinger_def : linearSinger F L = (mulLeftLinearEquiv F).range := rfl

variable {F L}

@[simp, grind =] theorem mem_linearSinger_iff {g : L ≃ₗ[F] L} :
    g ∈ linearSinger F L ↔ ∃ a : Lˣ, mulLeftLinearEquiv F a = g := Iff.rfl

/-- Every left-multiplication automorphism belongs to `SingerCycle.linearSinger` $F\ L$. -/
theorem mulLeftLinearEquiv_mem_linearSinger (a : Lˣ) :
    mulLeftLinearEquiv F a ∈ linearSinger F L := ⟨a, rfl⟩

/-- The linear Singer cycle `SingerCycle.linearSinger` $F\ L$ is abelian. -/
theorem linearSinger_comm {g₁ g₂ : L ≃ₗ[F] L} (hg₁ : g₁ ∈ linearSinger F L)
    (hg₂ : g₂ ∈ linearSinger F L) : g₁ * g₂ = g₂ * g₁ := by
  obtain ⟨a, rfl⟩ := hg₁; obtain ⟨b, rfl⟩ := hg₂; rw [← map_mul, ← map_mul, mul_comm]

variable (F L)

/-- The canonical group isomorphism $L^\times \simeq* \mathrm{Sin}(L/F)$. -/
noncomputable def linearSingerMulEquiv : Lˣ ≃* linearSinger F L :=
  MonoidHom.ofInjective (mulLeftLinearEquiv_injective F)

/-- Definitional unfolding of `SingerCycle.linearSingerMulEquiv`. -/
lemma linearSingerMulEquiv_def :
    linearSingerMulEquiv F L = MonoidHom.ofInjective (mulLeftLinearEquiv_injective F) := rfl

@[simp, grind =] theorem coe_linearSingerMulEquiv_apply (a : Lˣ) :
    (linearSingerMulEquiv F L a : L ≃ₗ[F] L) = mulLeftLinearEquiv F a := rfl

/-- Over a finite field $L$, `SingerCycle.linearSinger` $F\ L$ is cyclic. -/
instance instIsCyclicLinearSinger [Finite L] : IsCyclic (linearSinger F L) :=
  isCyclic_of_surjective (linearSingerMulEquiv F L).toMonoidHom
    (linearSingerMulEquiv F L).surjective

/-- Field closure: `(Algebra.lmul F L).range` equals $\{0\} \cup \{g.\mathrm{toLinearMap} \mid
g \in \mathrm{Sin}(L/F)\}$. -/
theorem range_lmul_eq_zero_union_linearSinger :
    ((Algebra.lmul F L).range : Set (L →ₗ[F] L)) =
      {0} ∪ {f : L →ₗ[F] L | ∃ g ∈ linearSinger F L, g.toLinearMap = f} := by
  ext f; simp only [SetLike.mem_coe, AlgHom.mem_range, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (eq_or_ne x 0).imp (fun h ↦ by simp [h])
    fun hx0 ↦ ⟨mulLeftLinearEquiv F (Units.mk0 x hx0), ⟨_, rfl⟩, by ext v; rfl⟩, ?_⟩
  rintro (rfl | ⟨_, ⟨a, rfl⟩, rfl⟩)
  · exact ⟨0, by ext v; simp⟩
  · exact ⟨(a : L), by ext v; rfl⟩

/-- The scalar multiplication homomorphism $F^\times \to* (L \simeq_F L)$. -/
def scalarLinearEquiv : Fˣ →* (L ≃ₗ[F] L) :=
  (mulLeftLinearEquiv F).comp (Units.map (algebraMap F L).toMonoidHom)

/-- Definitional unfolding of `SingerCycle.scalarLinearEquiv`. -/
lemma scalarLinearEquiv_def (c : Fˣ) :
    scalarLinearEquiv F L c =
      mulLeftLinearEquiv F (Units.map (algebraMap F L).toMonoidHom c) := rfl

@[simp, grind =] theorem scalarLinearEquiv_apply (c : Fˣ) (x : L) :
    scalarLinearEquiv F L c x = (c : F) • x := by simp [scalarLinearEquiv_def, Algebra.smul_def]

/-- The scalar subgroup of $L \simeq_F L$. -/
def scalarLinearEquivSubgroup : Subgroup (L ≃ₗ[F] L) := (scalarLinearEquiv F L).range

/-- Definitional unfolding of `SingerCycle.scalarLinearEquivSubgroup`. -/
lemma scalarLinearEquivSubgroup_def :
    scalarLinearEquivSubgroup F L = (scalarLinearEquiv F L).range := rfl

variable {F L}

@[simp, grind =] theorem mem_scalarLinearEquivSubgroup_iff {g : L ≃ₗ[F] L} :
    g ∈ scalarLinearEquivSubgroup F L ↔ ∃ c : Fˣ, scalarLinearEquiv F L c = g := Iff.rfl

variable (F L)

/-- Every scalar automorphism of $L / F$ belongs to `SingerCycle.linearSinger` $F\ L$. -/
theorem scalarLinearEquivSubgroup_le_linearSinger :
    scalarLinearEquivSubgroup F L ≤ linearSinger F L :=
  fun _ ⟨c, hc⟩ ↦ ⟨Units.map (algebraMap F L).toMonoidHom c, hc⟩

end BasicLinearSinger

section ScalarGL

/-- The scalar subgroup of $\mathrm{GL}_n(F)$. -/
def scalarGLSubgroup (n : ℕ) (F : Type*) [Field F] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).range

/-- Definitional unfolding of `SingerCycle.scalarGLSubgroup`. -/
lemma scalarGLSubgroup_def (n : ℕ) (F : Type*) [Field F] :
    scalarGLSubgroup n F = (Matrix.GeneralLinearGroup.scalar (Fin n)).range := rfl

@[simp, grind =] theorem mem_scalarGLSubgroup_iff {n : ℕ} {F : Type*} [Field F]
    {M : Matrix.GeneralLinearGroup (Fin n) F} :
    M ∈ scalarGLSubgroup n F ↔ ∃ c : Fˣ, Matrix.GeneralLinearGroup.scalar (Fin n) c = M := Iff.rfl

/-- `SingerCycle.scalarGLSubgroup` $n\ F$ equals the center of $\mathrm{GL}_n(F)$. -/
theorem scalarGLSubgroup_eq_center (n : ℕ) (F : Type*) [Field F] :
    scalarGLSubgroup n F = Subgroup.center (Matrix.GeneralLinearGroup (Fin n) F) :=
  (Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin n) (R := F)).symm

end ScalarGL

section MatrixTransportAndCenter

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- The canonical group isomorphism $(L \simeq_F L) \simeq* \mathrm{GL}_n(F)$ induced by an
$F$-basis $b$ of $L$ indexed by $\mathrm{Fin}\ n$. -/
noncomputable def linearEquivToGL {n : ℕ} (b : Module.Basis (Fin n) F L) :
    (L ≃ₗ[F] L) ≃* Matrix.GeneralLinearGroup (Fin n) F :=
  ((Matrix.GeneralLinearGroup.toLin' b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F L)).symm

/-- Definitional unfolding of `SingerCycle.linearEquivToGL`. -/
lemma linearEquivToGL_def {n : ℕ} (b : Module.Basis (Fin n) F L) :
    linearEquivToGL b = ((Matrix.GeneralLinearGroup.toLin' b).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv F L)).symm := rfl

@[simp, grind =] theorem linearEquivToGL_symm_apply {n : ℕ} (b : Module.Basis (Fin n) F L)
    (M : Matrix.GeneralLinearGroup (Fin n) F) (v : L) :
    (linearEquivToGL b).symm M v =
      Fintype.linearCombination F b (Matrix.mulVec (M : Matrix (Fin n) (Fin n) F) (b.repr v)) := by
  simpa [linearEquivToGL_def, MulEquiv.trans_apply] using
    Matrix.GeneralLinearGroup.toLin'_apply b M v

@[simp, grind =] theorem linearEquivToGL_scalarLinearEquiv {n : ℕ} (b : Module.Basis (Fin n) F L)
    (c : Fˣ) :
    linearEquivToGL b (scalarLinearEquiv F L c) = Matrix.GeneralLinearGroup.scalar (Fin n) c := by
  refine (linearEquivToGL b).symm.injective ?_
  rw [MulEquiv.symm_apply_apply]; ext v
  rw [linearEquivToGL_symm_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hmul : Matrix.mulVec (Matrix.diagonal fun _ : Fin n ↦ (c : F)) (b.repr v) =
      (c : F) • (b.repr v : Fin n → F) := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal]
  rw [hmul, map_smul, Fintype.linearCombination_apply, Module.Basis.sum_repr,
    scalarLinearEquiv_apply]

/-- The matrix linear Singer cycle in $\mathrm{GL}_n(F)$ associated with a basis $b$ of $L / F$. -/
noncomputable def linearSingerMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (linearSinger F L).map (linearEquivToGL b).toMonoidHom

/-- Definitional unfolding of `SingerCycle.linearSingerMatrix`. -/
lemma linearSingerMatrix_def {n : ℕ} (b : Module.Basis (Fin n) F L) :
    linearSingerMatrix b = (linearSinger F L).map (linearEquivToGL b).toMonoidHom := rfl

@[simp, grind =] theorem mem_linearSingerMatrix_iff {n : ℕ} (b : Module.Basis (Fin n) F L)
    {M : Matrix.GeneralLinearGroup (Fin n) F} :
    M ∈ linearSingerMatrix b ↔ (linearEquivToGL b).symm M ∈ linearSinger F L :=
  ⟨fun ⟨_, hg, hM⟩ ↦ hM ▸ by simpa using hg,
    fun h ↦ ⟨(linearEquivToGL b).symm M, h, (linearEquivToGL b).apply_symm_apply M⟩⟩

/-- Transporting `SingerCycle.scalarLinearEquivSubgroup` $F\ L$ along `SingerCycle.linearEquivToGL`
$b$ yields `SingerCycle.scalarGLSubgroup` $n\ F$. -/
theorem map_scalarLinearEquivSubgroup_eq_scalarGLSubgroup {n : ℕ} (b : Module.Basis (Fin n) F L) :
    (scalarLinearEquivSubgroup F L).map (linearEquivToGL b).toMonoidHom =
      scalarGLSubgroup n F := by
  ext M; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_scalarLinearEquivSubgroup_iff,
    mem_scalarGLSubgroup_iff]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, hM⟩ ↦ ⟨c, (linearEquivToGL_scalarLinearEquiv b c).symm.trans hM⟩,
    fun ⟨c, hM⟩ ↦ ⟨scalarLinearEquiv F L c, ⟨c, rfl⟩,
      (linearEquivToGL_scalarLinearEquiv b c).trans hM⟩⟩

variable (F L) in
/-- For any finite-dimensional field extension $L / F$, `SingerCycle.scalarLinearEquivSubgroup`
$F\ L$ equals `Subgroup.center (L ≃ₗ[F] L)`. -/
theorem scalarLinearEquivSubgroup_eq_center [FiniteDimensional F L] :
    scalarLinearEquivSubgroup F L = Subgroup.center (L ≃ₗ[F] L) := by
  let b := Module.finBasis F L
  refine Subgroup.map_injective (f := (linearEquivToGL b).toMonoidHom)
    (linearEquivToGL b).injective ?_
  rw [map_scalarLinearEquivSubgroup_eq_scalarGLSubgroup, scalarGLSubgroup_eq_center]
  ext M; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_center_iff]
  refine ⟨fun hM ↦ ⟨(linearEquivToGL b).symm M, fun g ↦ (linearEquivToGL b).injective ?_,
      (linearEquivToGL b).apply_symm_apply M⟩, ?_⟩
  · rw [map_mul, map_mul, (linearEquivToGL b).apply_symm_apply]; exact hM (linearEquivToGL b g)
  · rintro ⟨g, hg, rfl⟩ N
    simpa using congrArg (linearEquivToGL b) (hg ((linearEquivToGL b).symm N))

end MatrixTransportAndCenter

section FrobeniusAndNormalizer

variable (F L : Type*) [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

/-- The Frobenius $F$-linear automorphism $x \mapsto x^{|F|}$ of a finite field extension $L / F$.
-/
noncomputable def frobeniusLinearEquiv : L ≃ₗ[F] L :=
  let _ : Fintype F := Fintype.ofFinite F
  (FiniteField.frobeniusAlgEquivOfAlgebraic F L).toLinearEquiv

/-- Definitional underlying function of `SingerCycle.frobeniusLinearEquiv`. -/
lemma frobeniusLinearEquiv_def :
    (frobeniusLinearEquiv F L : L → L) = fun x ↦ x ^ Nat.card F := by
  funext x; let _ : Fintype F := Fintype.ofFinite F
  change FiniteField.frobeniusAlgEquivOfAlgebraic F L x = x ^ Nat.card F
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

@[simp, grind =] theorem frobeniusLinearEquiv_apply (x : L) :
    frobeniusLinearEquiv F L x = x ^ Nat.card F := congrFun (frobeniusLinearEquiv_def F L) x

@[simp, grind =] theorem frobeniusLinearEquiv_pow_apply (j : ℕ) (x : L) :
    (frobeniusLinearEquiv F L ^ j) x = x ^ (Nat.card F ^ j) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, frobeniusLinearEquiv_apply, ← pow_mul, ← pow_succ]

@[simp, grind =] theorem frobeniusLinearEquiv_zpow_one (k : ℤ) :
    (frobeniusLinearEquiv F L ^ k) 1 = 1 :=
  Subgroup.zpowers_le.mpr (show frobeniusLinearEquiv F L ∈ MulAction.stabilizer (L ≃ₗ[F] L) (1 : L)
    by change frobeniusLinearEquiv F L 1 = 1; rw [frobeniusLinearEquiv_apply, one_pow]) ⟨k, rfl⟩

/-- Conjugating left multiplication by $a \in L^\times$ by `SingerCycle.frobeniusLinearEquiv` $F\ L$
yields left multiplication by $a^{|F|}$. -/
theorem frobeniusLinearEquiv_conj_mulLeft (a : Lˣ) :
    frobeniusLinearEquiv F L * mulLeftLinearEquiv F a * (frobeniusLinearEquiv F L)⁻¹ =
      mulLeftLinearEquiv F (a ^ Nat.card F) := by
  ext x; change frobeniusLinearEquiv F L ((a : L) * (frobeniusLinearEquiv F L).symm x) = _
  rw [frobeniusLinearEquiv_apply, mul_pow, mulLeftLinearEquiv_apply, Units.val_pow_eq_pow_val]
  congr 1; rw [← frobeniusLinearEquiv_apply F L, LinearEquiv.apply_symm_apply]

/-- Iterated Frobenius conjugation of left multiplication by $a \in L^\times$. -/
theorem frobeniusLinearEquiv_pow_conj_mulLeft (j : ℕ) (a : Lˣ) :
    frobeniusLinearEquiv F L ^ j * mulLeftLinearEquiv F a * (frobeniusLinearEquiv F L ^ j)⁻¹ =
      mulLeftLinearEquiv F (a ^ (Nat.card F ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show frobeniusLinearEquiv F L ^ (j + 1) * mulLeftLinearEquiv F a *
        (frobeniusLinearEquiv F L ^ (j + 1))⁻¹ = frobeniusLinearEquiv F L *
        (frobeniusLinearEquiv F L ^ j * mulLeftLinearEquiv F a *
          (frobeniusLinearEquiv F L ^ j)⁻¹) * (frobeniusLinearEquiv F L)⁻¹ by
      rw [pow_succ', mul_inv_rev]; group, ih, frobeniusLinearEquiv_conj_mulLeft, ← pow_mul,
      mul_comm (Nat.card F ^ j), ← pow_succ']

/-- The multiplicative order of `SingerCycle.frobeniusLinearEquiv` $F\ L$ equals $[L : F]$. -/
theorem orderOf_frobeniusLinearEquiv :
    orderOf (frobeniusLinearEquiv F L) = Module.finrank F L := by
  let _ : Fintype F := Fintype.ofFinite F
  let ι : Gal(L/F) →* (L ≃ₗ[F] L) :=
    { toFun := AlgEquiv.toLinearEquiv, map_one' := by ext x; rfl
      map_mul' := fun _ _ ↦ by ext x; rfl }
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F L]
  exact orderOf_injective ι (fun _ _ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x) _

/-- Raising `SingerCycle.frobeniusLinearEquiv` $F\ L$ to $[L : F]$ yields the identity. -/
theorem frobeniusLinearEquiv_pow_finrank :
    frobeniusLinearEquiv F L ^ Module.finrank F L = 1 := by
  rw [← orderOf_frobeniusLinearEquiv F L, pow_orderOf_eq_one]

/-- The Frobenius normalizer $\mathrm{Sin}(L/F) \rtimes \langle \varphi \rangle \le (L \simeq_F L)$.
-/
noncomputable def linearSingerNormalizer : Subgroup (L ≃ₗ[F] L) :=
  linearSinger F L ⊔ Subgroup.zpowers (frobeniusLinearEquiv F L)

/-- Definitional unfolding of `SingerCycle.linearSingerNormalizer`. -/
lemma linearSingerNormalizer_def :
    linearSingerNormalizer F L = linearSinger F L ⊔ Subgroup.zpowers (frobeniusLinearEquiv F L) :=
  rfl

/-- The linear Singer cycle is contained in its Frobenius normalizer. -/
theorem linearSinger_le_linearSingerNormalizer :
    linearSinger F L ≤ linearSingerNormalizer F L := le_sup_left

/-- The Frobenius automorphism belongs to `SingerCycle.linearSingerNormalizer` $F\ L$. -/
theorem frobeniusLinearEquiv_mem_linearSingerNormalizer :
    frobeniusLinearEquiv F L ∈ linearSingerNormalizer F L :=
  (le_sup_right : Subgroup.zpowers (frobeniusLinearEquiv F L) ≤ linearSingerNormalizer F L)
    (Subgroup.mem_zpowers _)

/-- The scalar subgroup is contained in `SingerCycle.linearSingerNormalizer` $F\ L$. -/
theorem scalarLinearEquivSubgroup_le_linearSingerNormalizer :
    scalarLinearEquivSubgroup F L ≤ linearSingerNormalizer F L :=
  (scalarLinearEquivSubgroup_le_linearSinger F L).trans (linearSinger_le_linearSingerNormalizer F L)

/-- The linear Singer cycle and the cyclic subgroup generated by Frobenius intersect trivially. -/
theorem linearSinger_inf_zpowers_frobenius_eq_bot :
    linearSinger F L ⊓ Subgroup.zpowers (frobeniusLinearEquiv F L) = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨⟨a, rfl⟩, ⟨k, hk⟩⟩; rw [Subgroup.mem_bot]
  have ha : a = 1 := Units.ext <| by
    have hval := DFunLike.congr_fun hk 1
    rw [frobeniusLinearEquiv_zpow_one, mulLeftLinearEquiv_apply, mul_one] at hval; exact hval.symm
  rw [ha, map_one]

private lemma frobeniusLinearEquiv_pow_mod_finrank (k : ℕ) :
    frobeniusLinearEquiv F L ^ (k % Module.finrank F L) = frobeniusLinearEquiv F L ^ k := by
  rw [← orderOf_frobeniusLinearEquiv F L, pow_mod_orderOf]

private lemma frobeniusLinearEquiv_zpow_eq_pow_natMod (k : ℤ) :
    ∃ j : ℕ, j < Module.finrank F L ∧ frobeniusLinearEquiv F L ^ k = frobeniusLinearEquiv F L ^ j
    := by
  have : 0 < Module.finrank F L := Module.finrank_pos
  exact ⟨(k % (Module.finrank F L : ℤ)).toNat,
    by have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < Module.finrank F L); omega,
    by rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (by positivity)),
      ← orderOf_frobeniusLinearEquiv F L, zpow_mod_orderOf]⟩

private lemma units_pow_card_pow_mod (a : Lˣ) (k : ℕ) :
    a ^ (Nat.card F ^ (k % Module.finrank F L)) = a ^ (Nat.card F ^ k) := Units.ext <| by
  simpa using DFunLike.congr_fun (frobeniusLinearEquiv_pow_mod_finrank F L k) (a : L)

variable {F L}

/-- Uniqueness of the semilinear normal form $v \mapsto a v^{|F|^j}$ ($a \in L^\times$,
$j < [L : F]$). -/
theorem linearSingerNormalizer_repr_unique {a₁ a₂ : Lˣ} {j₁ j₂ : ℕ}
    (hj₁ : j₁ < Module.finrank F L) (hj₂ : j₂ < Module.finrank F L)
    (heq : ∀ v : L, (a₁ : L) * v ^ (Nat.card F ^ j₁) = (a₂ : L) * v ^ (Nat.card F ^ j₂)) :
    a₁ = a₂ ∧ j₁ = j₂ := by
  have ha : a₁ = a₂ := Units.ext (by simpa using heq 1)
  subst ha; refine ⟨rfl, ?_⟩
  have hφ : frobeniusLinearEquiv F L ^ j₁ = frobeniusLinearEquiv F L ^ j₂ := by
    ext v; rw [frobeniusLinearEquiv_pow_apply, frobeniusLinearEquiv_pow_apply]
    exact mul_left_cancel₀ a₁.ne_zero (heq v)
  wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
  · exact (this hj₂ hj₁ (fun v ↦ (heq v).symm) hφ.symm (le_of_not_ge hle)).symm
  have hdvd : Module.finrank F L ∣ j₂ - j₁ :=
    orderOf_frobeniusLinearEquiv F L ▸ orderOf_dvd_iff_pow_eq_one.mpr
      (mul_left_cancel (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hφ]))
  have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega); omega

/-- Normal-form characterization of `SingerCycle.linearSingerNormalizer` $F\ L$. -/
theorem mem_linearSingerNormalizer_iff {g : L ≃ₗ[F] L} :
    g ∈ linearSingerNormalizer F L ↔
      ∃ (a : Lˣ) (j : ℕ), j < Module.finrank F L ∧ ∀ v : L, g v = (a : L) * v ^ (Nat.card F ^ j)
    := by
  let S : Subgroup (L ≃ₗ[F] L) :=
    { carrier := {g | ∃ (a : Lˣ) (j : ℕ), j < Module.finrank F L ∧
        g = mulLeftLinearEquiv F a * frobeniusLinearEquiv F L ^ j}
      one_mem' := ⟨1, 0, Module.finrank_pos, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, j, _, rfl⟩ ⟨b, k, _, rfl⟩
        refine ⟨a * b ^ (Nat.card F ^ j), (j + k) % Module.finrank F L,
          Nat.mod_lt _ Module.finrank_pos, ?_⟩
        rw [frobeniusLinearEquiv_pow_mod_finrank, pow_add, map_mul,
          ← frobeniusLinearEquiv_pow_conj_mulLeft]; group
      inv_mem' := by
        rintro _ ⟨a, j, _, rfl⟩
        obtain ⟨k, hk, hφk⟩ := frobeniusLinearEquiv_zpow_eq_pow_natMod F L (-(j : ℤ))
        refine ⟨a⁻¹ ^ (Nat.card F ^ k), k, hk, ?_⟩
        rw [mul_inv_rev, show (frobeniusLinearEquiv F L ^ j)⁻¹ = frobeniusLinearEquiv F L ^ k by
          rw [← zpow_natCast, ← zpow_neg, hφk], ← map_inv,
          ← frobeniusLinearEquiv_pow_conj_mulLeft]; group }
  have hS : linearSingerNormalizer F L = S := le_antisymm
    (sup_le (fun _ ⟨a, ha⟩ ↦ ⟨a, 0, Module.finrank_pos, by simpa using ha.symm⟩)
      (fun _ ⟨k, hk⟩ ↦ let ⟨j, hj, hφj⟩ := frobeniusLinearEquiv_zpow_eq_pow_natMod F L k
        ⟨1, j, hj, by simp [← hk, hφj]⟩))
    (fun _ ⟨a, j, _, hg⟩ ↦ hg ▸ (linearSingerNormalizer F L).mul_mem
      (linearSinger_le_linearSingerNormalizer F L ⟨a, rfl⟩)
      ((le_sup_right : Subgroup.zpowers (frobeniusLinearEquiv F L) ≤ linearSingerNormalizer F L)
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j)))
  rw [hS]
  exact ⟨fun ⟨a, j, hj, hg⟩ ↦ ⟨a, j, hj, fun v ↦ by rw [hg]; simp⟩,
    fun ⟨a, j, hj, hv⟩ ↦ ⟨a, j, hj, by ext v; simpa using hv v⟩⟩

variable (F L)

/-- The action homomorphism $\mathrm{Multiplicative}(\mathbb{Z}/[L : F]\mathbb{Z}) \to*
\mathrm{MulAut}(L^\times)$ sending $k$ to $a \mapsto a^{|F|^{k.\mathrm{val}}}$. -/
noncomputable def frobeniusMulAutHom :
    Multiplicative (ZMod (Module.finrank F L)) →* MulAut Lˣ where
  toFun k :=
    { toFun := fun a ↦ a ^ (Nat.card F ^ (Multiplicative.toAdd k).val)
      invFun := fun a ↦ a ^ (Nat.card F ^ (Module.finrank F L - (Multiplicative.toAdd k).val))
      left_inv := fun a ↦ by
        have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
        simp [← pow_mul, ← pow_add, Nat.add_sub_cancel' (le_of_lt (ZMod.val_lt _)),
          ← units_pow_card_pow_mod F L a]
      right_inv := fun a ↦ by
        have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
        simp [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt (ZMod.val_lt _)),
          ← units_pow_card_pow_mod F L a]
      map_mul' := fun a b ↦ mul_pow a b _ }
  map_one' := MulEquiv.ext fun a ↦ by simp
  map_mul' k₁ k₂ := MulEquiv.ext fun a ↦ by
    have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
    change a ^ (Nat.card F ^ (Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂).val) =
      (a ^ (Nat.card F ^ (Multiplicative.toAdd k₂).val)) ^
        (Nat.card F ^ (Multiplicative.toAdd k₁).val)
    rw [ZMod.val_add, units_pow_card_pow_mod, ← pow_mul, ← pow_add, add_comm]

/-- Definitional unfolding of `SingerCycle.frobeniusMulAutHom`. -/
lemma frobeniusMulAutHom_def (k : Multiplicative (ZMod (Module.finrank F L))) (a : Lˣ) :
    frobeniusMulAutHom F L k a = a ^ (Nat.card F ^ (Multiplicative.toAdd k).val) := rfl

@[simp, grind =] theorem frobeniusMulAutHom_apply
    (k : Multiplicative (ZMod (Module.finrank F L))) (a : Lˣ) :
    frobeniusMulAutHom F L k a = a ^ (Nat.card F ^ (Multiplicative.toAdd k).val) := rfl

/-- The canonical group isomorphism between `SingerCycle.linearSingerNormalizer` $F\ L$ and
$L^\times \rtimes \mathrm{Multiplicative}(\mathbb{Z}/[L : F]\mathbb{Z})$. -/
noncomputable def linearSingerNormalizerMulEquiv :
    linearSingerNormalizer F L ≃*
      Lˣ ⋊[frobeniusMulAutHom F L] Multiplicative (ZMod (Module.finrank F L)) :=
  let φ : Lˣ ⋊[frobeniusMulAutHom F L] Multiplicative (ZMod (Module.finrank F L)) →*
      linearSingerNormalizer F L :=
    { toFun := fun x ↦ ⟨mulLeftLinearEquiv F x.left *
          frobeniusLinearEquiv F L ^ (Multiplicative.toAdd x.right).val,
        (linearSingerNormalizer F L).mul_mem (linearSinger_le_linearSingerNormalizer F L ⟨_, rfl⟩)
          ((le_sup_right : Subgroup.zpowers _ ≤ _) (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _))⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext <| by
        have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
        dsimp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul]
        rw [Subgroup.coe_mul, ZMod.val_add, frobeniusLinearEquiv_pow_mod_finrank, pow_add,
          frobeniusMulAutHom_apply, map_mul, ← frobeniusLinearEquiv_pow_conj_mulLeft]; group }
  (MulEquiv.ofBijective φ <| by
    have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
    refine ⟨fun x y h ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨hl, hr⟩ := linearSingerNormalizer_repr_unique (ZMod.val_lt _) (ZMod.val_lt _)
        fun v ↦ by simpa [φ] using DFunLike.congr_fun (congrArg Subtype.val h) v
      exact SemidirectProduct.ext hl (Multiplicative.toAdd.injective (ZMod.val_injective _ hr))
    · obtain ⟨a, j, hj, hv⟩ := mem_linearSingerNormalizer_iff.mp g.property
      refine ⟨⟨a, Multiplicative.ofAdd (j : ZMod (Module.finrank F L))⟩, Subtype.ext ?_⟩
      ext v; simpa [φ, ZMod.val_natCast, Nat.mod_eq_of_lt hj] using (hv v).symm).symm

@[simp, grind =] theorem coe_linearSingerNormalizerMulEquiv_symm_apply
    (x : Lˣ ⋊[frobeniusMulAutHom F L] Multiplicative (ZMod (Module.finrank F L))) (v : L) :
    ((linearSingerNormalizerMulEquiv F L).symm x : L ≃ₗ[F] L) v =
      (x.left : L) * v ^ (Nat.card F ^ (Multiplicative.toAdd x.right).val) := by
  change (mulLeftLinearEquiv F x.left *
    frobeniusLinearEquiv F L ^ (Multiplicative.toAdd x.right).val) v = _; simp

/-- The cardinality of `SingerCycle.linearSinger` $F\ L$ is $|F|^{[L : F]} - 1$. -/
theorem natCard_linearSinger :
    Nat.card (linearSinger F L) = Nat.card F ^ Module.finrank F L - 1 := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  rw [← Nat.card_congr (linearSingerMulEquiv F L).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_units, Module.card_eq_pow_finrank (K := F), Nat.card_eq_fintype_card]

/-- The cardinality of `SingerCycle.linearSingerNormalizer` $F\ L$ is
$[L : F] \cdot (|F|^{[L : F]} - 1)$. -/
theorem natCard_linearSingerNormalizer :
    Nat.card (linearSingerNormalizer F L) =
      Module.finrank F L * (Nat.card F ^ Module.finrank F L - 1) := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
  rw [Nat.card_congr (linearSingerNormalizerMulEquiv F L).toEquiv,
    Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := ZMod (Module.finrank F L)),
    Fintype.card_units, ZMod.card, Module.card_eq_pow_finrank (K := F), Nat.card_eq_fintype_card,
    mul_comm]

variable {F L}

/-- The matrix Frobenius normalizer in $\mathrm{GL}_n(F)$ associated with a basis $b$ of $L / F$. -/
noncomputable def linearSingerNormalizerMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) :=
  (linearSingerNormalizer F L).map (linearEquivToGL b).toMonoidHom

/-- Definitional unfolding of `SingerCycle.linearSingerNormalizerMatrix`. -/
lemma linearSingerNormalizerMatrix_def {n : ℕ} (b : Module.Basis (Fin n) F L) :
    linearSingerNormalizerMatrix b =
      (linearSingerNormalizer F L).map (linearEquivToGL b).toMonoidHom := rfl

@[simp, grind =] theorem mem_linearSingerNormalizerMatrix_iff {n : ℕ}
    (b : Module.Basis (Fin n) F L) {M : Matrix.GeneralLinearGroup (Fin n) F} :
    M ∈ linearSingerNormalizerMatrix b ↔ (linearEquivToGL b).symm M ∈ linearSingerNormalizer F L :=
  ⟨fun ⟨_, hg, hM⟩ ↦ hM ▸ by simpa using hg,
    fun h ↦ ⟨(linearEquivToGL b).symm M, h, (linearEquivToGL b).apply_symm_apply M⟩⟩

/-- The cardinality of `SingerCycle.linearSingerMatrix` $b$ is $|F|^n - 1$. -/
theorem natCard_linearSingerMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) :
    Nat.card (linearSingerMatrix b) = Nat.card F ^ n - 1 := by
  rw [linearSingerMatrix_def, Subgroup.card_map_of_injective (linearEquivToGL b).injective,
    natCard_linearSinger, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- The cardinality of `SingerCycle.linearSingerNormalizerMatrix` $b$ is $n \cdot (|F|^n - 1)$. -/
theorem natCard_linearSingerNormalizerMatrix {n : ℕ} (b : Module.Basis (Fin n) F L) :
    Nat.card (linearSingerNormalizerMatrix b) = n * (Nat.card F ^ n - 1) := by
  rw [linearSingerNormalizerMatrix_def,
    Subgroup.card_map_of_injective (linearEquivToGL b).injective,
    natCard_linearSingerNormalizer, Module.finrank_eq_card_basis b, Fintype.card_fin]

end FrobeniusAndNormalizer

section PrimeOrderAndFixedSubmodule

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private def toIntLinearEquivHom : (L ≃ₗ[F] L) →* (L ≃ₗ[ℤ] L) :=
  { toFun := fun g ↦ g.toAddEquiv.toIntLinearEquiv, map_one' := by ext x; rfl
    map_mul' := fun _ _ ↦ by ext x; rfl }

private lemma orderOf_toIntLinearEquiv (g : L ≃ₗ[F] L) :
    orderOf g.toAddEquiv.toIntLinearEquiv = orderOf g :=
  orderOf_injective (toIntLinearEquivHom (F := F) (L := L))
    (fun _ _ h ↦ LinearEquiv.ext fun x ↦ DFunLike.congr_fun h x) g

variable [Finite F] [Finite L]

omit [Finite F] in
private lemma frobeniusRingEquiv_pow_apply [Fintype F] (j : ℕ) (v : L) :
    ((FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingEquiv ^ j) v = v ^ (Nat.card F ^ j) := by
  induction j generalizing v with
  | zero => simp
  | succ j ih =>
    rw [pow_succ']
    change FiniteField.frobeniusAlgEquivOfAlgebraic F L
      (((FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingEquiv ^ j) v) = _
    rw [ih, FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]
    dsimp only; rw [← pow_mul, ← pow_succ]

omit [Finite F] in
private lemma toIntLinearEquiv_eq_semilinearAddAut [Fintype F] {g : L ≃ₗ[F] L} {a : Lˣ} {j : ℕ}
    (hg : ∀ v : L, g v = (a : L) * v ^ (Nat.card F ^ j)) :
    g.toAddEquiv.toIntLinearEquiv = PaperLib.SemilinearGroup.semilinearAddAut a
      ((FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingEquiv ^ j) := by
  ext v
  rw [PaperLib.SemilinearGroup.semilinearAddAut_apply, frobeniusRingEquiv_pow_apply, ← hg v]
  rfl

private lemma dvd_of_prime_dvd_mul_geom_sum {M r t : ℕ} (hr : r.Prime) (hM : 2 ≤ M)
    (hdvd : M ^ r - 1 ∣ r * t) : M - 1 ∣ t := by
  have hgeom : (M - 1) * (∑ k ∈ Finset.range r, M ^ k) = M ^ r - 1 := by
    zify [Nat.one_le_pow r M (by omega), (by omega : 1 ≤ M)]
    simpa [mul_comm] using geom_sum_mul (M : ℤ) r
  rw [← hgeom] at hdvd
  by_cases hrm : r ∣ M - 1
  · have hr_geom : r ∣ ∑ k ∈ Finset.range r, M ^ k := by
      have hsub : ((M : ℤ) - 1) ∣ (∑ k ∈ Finset.range r, (M : ℤ) ^ k) - (r : ℤ) := by
        rw [show (∑ k ∈ Finset.range r, (M : ℤ) ^ k) - (r : ℤ) =
            ∑ k ∈ Finset.range r, ((M : ℤ) ^ k - 1) by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_one]]
        exact Finset.dvd_sum fun k _ ↦ by simpa using sub_dvd_pow_sub_pow (M : ℤ) 1 k
      obtain ⟨c, hc⟩ := hrm
      have hr_int : (r : ℤ) ∣ (M : ℤ) - 1 := ⟨(c : ℤ), by omega⟩
      exact_mod_cast (by simpa using dvd_add (hr_int.trans hsub) (dvd_refl (r : ℤ)) :
        (r : ℤ) ∣ ∑ k ∈ Finset.range r, (M : ℤ) ^ k)
    obtain ⟨c, hc⟩ := hr_geom; rw [hc, mul_left_comm] at hdvd
    exact (dvd_mul_right (M - 1) c).trans ((mul_dvd_mul_iff_left hr.ne_zero).mp hdvd)
  · exact (hr.coprime_iff_not_dvd.mpr hrm).symm.dvd_of_dvd_mul_left
      ((dvd_mul_right (M - 1) _).trans hdvd)

/-- Prime-order normal form for elements of `SingerCycle.linearSingerNormalizer` $F\ L$: if $g$ has
prime order $r \mid n = [L : F]$, $\theta$ generates $L^\times$, and $g(v) = a v^{|F|^j}$ with
$j < n$, then $(n / r) \mid j$ and $a = \theta^{j_1 (|F|^{n/r} - 1)}$ for some $j_1 \in \mathbb{N}$.
-/
theorem exists_pow_sub_one_dvd_of_prime_order {g : L ≃ₗ[F] L} {r : ℕ} (hr : r.Prime)
    (hord : orderOf g = r) (hrn : r ∣ Module.finrank F L) {θ : Lˣ}
    (hθ : Subgroup.zpowers θ = ⊤) {a : Lˣ} {j : ℕ} (hj : j < Module.finrank F L)
    (hg : ∀ v : L, g v = (a : L) * v ^ (Nat.card F ^ j)) :
    Module.finrank F L / r ∣ j ∧
      ∃ j₁ : ℕ, a = θ ^ (j₁ * (Nat.card F ^ (Module.finrank F L / r) - 1)) := by
  classical
  have : Fintype F := Fintype.ofFinite F; have : Fintype L := Fintype.ofFinite L
  have hq : 2 ≤ Nat.card F := Nat.card_eq_fintype_card (α := F) ▸ Fintype.one_lt_card
  set n := Module.finrank F L with hn_def
  have hθ_ord : orderOf θ = Nat.card F ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers fun x ↦ by rw [hθ]; trivial,
      Nat.card_eq_fintype_card, Fintype.card_units, Module.card_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card]
  have hθ_pos : 0 < orderOf θ := orderOf_pos θ
  obtain ⟨k_int, hk_int⟩ : a ∈ Subgroup.zpowers θ := by rw [hθ]; trivial
  let t : ℕ := (k_int % (orderOf θ : ℤ)).toNat
  have ha_pow : θ ^ t = a := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k_int (by positivity)),
      zpow_mod_orderOf]; exact hk_int
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F L
  have hφ_zpow : ∀ x : Lˣ, PaperLib.SemilinearGroup.ringAutToMulAut L φ.toRingEquiv x =
      x ^ (Nat.card F : ℤ) := fun x ↦ Units.ext <| by
    rw [PaperLib.SemilinearGroup.coe_ringAutToMulAut_apply, zpow_natCast, Units.val_pow_eq_pow_val]
    change φ (x : L) = _
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]
  have hsemipow : PaperLib.SemilinearGroup.semilinearAddAut a (φ.toRingEquiv ^ j) ^ r = 1 := by
    rw [← toIntLinearEquiv_eq_semilinearAddAut hg]
    change (toIntLinearEquivHom (F := F) (L := L) g) ^ r = 1
    rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
  rw [PaperLib.SemilinearGroup.semilinearAddAut_pow_of_zpow hφ_zpow] at hsemipow
  have hinj := PaperLib.SemilinearGroup.semilinearHom_injective L
    (show PaperLib.SemilinearGroup.semilinearHom L
      ⟨a ^ (∑ k ∈ Finset.range r, (Nat.card F : ℤ) ^ (j * k)), φ.toRingEquiv ^ (j * r)⟩ =
      PaperLib.SemilinearGroup.semilinearHom L 1 by
    rw [PaperLib.SemilinearGroup.semilinearHom_def, map_one]; exact hsemipow)
  have hunit_eq : a ^ (∑ k ∈ Finset.range r, (Nat.card F : ℤ) ^ (j * k)) = 1 :=
    congrArg SemidirectProduct.left hinj
  have hφ_jr : frobeniusLinearEquiv F L ^ (j * r) = 1 := by
    ext v; rw [frobeniusLinearEquiv_pow_apply, ← frobeniusRingEquiv_pow_apply]
    exact (RingEquiv.congr_fun (congrArg SemidirectProduct.right hinj) v : _)
  have hdiv_dvd_j : n / r ∣ j := (mul_dvd_mul_iff_right hr.ne_zero).mp <| by
    rw [Nat.div_mul_cancel hrn, hn_def, ← orderOf_frobeniusLinearEquiv F L]
    exact orderOf_dvd_iff_pow_eq_one.mpr hφ_jr
  have hqnr : 2 ≤ Nat.card F ^ (n / r) := le_trans hq (Nat.le_self_pow
    (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd Module.finrank_pos hrn) hr.pos)) _)
  refine ⟨hdiv_dvd_j, ?_⟩
  obtain ⟨m, hm⟩ := hdiv_dvd_j
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [mul_zero] at hm; subst hm
    simp only [zero_mul, pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zpow_natCast] at hunit_eq
    obtain ⟨j₁, hj₁⟩ := dvd_of_prime_dvd_mul_geom_sum hr hqnr <| by
      rw [← pow_mul, Nat.div_mul_cancel hrn, ← hθ_ord, mul_comm]
      exact orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_mul, ha_pow, hunit_eq])
    exact ⟨j₁, by rw [← ha_pow, hj₁, mul_comm]⟩
  · have hcop : Nat.Coprime m r := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.pos_of_ne_zero hm0)
      (Nat.lt_of_mul_lt_mul_left (by rw [← hm, Nat.div_mul_cancel hrn]; exact hj)))).symm
    have hΦ : ∑ k ∈ Finset.range r, ((Nat.card F : ℤ) ^ (n / r)) ^ k ≠ 0 :=
      ne_of_gt (Finset.sum_pos (fun k _ ↦ by positivity) ⟨0, Finset.mem_range.mpr hr.pos⟩)
    have hθ_abs : orderOf θ = ((Nat.card F : ℤ) ^ n - 1).natAbs := by
      rw [hθ_ord, ← Int.natAbs_natCast (Nat.card F ^ n - 1)]
      congr 1; rw [Nat.cast_sub (Nat.one_le_pow n _ (by omega)), Nat.cast_pow, Nat.cast_one]
    have hpow_zpow : (θ ^ (t : ℤ)) ^ (∑ k ∈ Finset.range r, (Nat.card F : ℤ) ^ (n * m * k / r))
        = 1 := by
      rw [zpow_natCast, ha_pow]; convert hunit_eq using 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n * m * k / r = j * k by
        rw [show n * m * k = r * (j * k) by
          rw [← Nat.div_mul_cancel hrn, hm]; ring, Nat.mul_div_right _ hr.pos]]
    obtain ⟨j₁_int, hj₁_t, _⟩ :=
      PaperLib.SemilinearGroup.exists_zpow_eq_of_zpow_geom_sum_eq_one hrn hcop hΦ hθ_abs hpow_zpow
    have hj₁_nn : 0 ≤ j₁_int := by
      have : (2 : ℤ) ≤ (Nat.card F : ℤ) ^ (n / r) := by exact_mod_cast hqnr
      nlinarith
    refine ⟨j₁_int.toNat, by
      rw [← ha_pow]; congr 1
      exact_mod_cast (by
        rw [Int.toNat_of_nonneg hj₁_nn, Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
        exact hj₁_t : (t : ℤ) = (j₁_int.toNat : ℤ) * ((Nat.card F ^ (n / r) - 1 : ℕ) : ℤ))⟩

/-- Fixed-point subspace dimension dichotomy for prime-order elements of
`SingerCycle.linearSingerNormalizer` $F\ L$: $\dim_F \ker(g - \mathrm{id})$ is either $0$ or
$[L : F] / r$. -/
theorem finrank_fixedSubmodule_eq_zero_or_div {g : L ≃ₗ[F] L}
    (hg : g ∈ linearSingerNormalizer F L) {r : ℕ} (hr : r.Prime) (hord : orderOf g = r) :
    Module.finrank F (LinearMap.ker (g.toLinearMap - LinearMap.id)) = 0 ∨
      Module.finrank F (LinearMap.ker (g.toLinearMap - LinearMap.id)) = Module.finrank F L / r
    := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨a, j, _, hv⟩ := mem_linearSingerNormalizer_iff.mp hg
  let σ : Gal(L/F) := FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ j
  have hσ_pow : ∀ x : L, σ x = x ^ (Nat.card F ^ j) := fun x ↦ by
    change (FiniteField.frobeniusAlgEquivOfAlgebraic F L ^ j) x = _
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      Nat.card_eq_fintype_card]
  have hker :
      LinearMap.ker (g.toLinearMap - LinearMap.id) =
        PaperLib.SemilinearGroup.fixedSubmodule F a σ := by
    ext v; simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.id_apply, sub_eq_zero, PaperLib.SemilinearGroup.mem_fixedSubmodule_iff, hv v,
      hσ_pow v]
  have hord_semi : orderOf (PaperLib.SemilinearGroup.semilinearAddAut a σ.toRingEquiv) = r := by
    rw [show σ.toRingEquiv = (FiniteField.frobeniusAlgEquivOfAlgebraic F L).toRingEquiv ^ j from
        RingEquiv.ext fun x ↦ (hσ_pow x).trans (frobeniusRingEquiv_pow_apply j x).symm,
      ← toIntLinearEquiv_eq_semilinearAddAut hv, orderOf_toIntLinearEquiv, hord]
  rw [hker]
  exact (PaperLib.SemilinearGroup.finrank_fixedSubmodule_eq_zero_or_div F hr
    hord_semi).imp_right And.right

end PrimeOrderAndFixedSubmodule

section CoprimeConjugacyBound

variable {F L : Type*} [Field F] [Finite F] [Field L] [Finite L] [Algebra F L]

omit [Finite F] [Finite L] in
private lemma minpoly_aeval_eq_zero_of_isConj {a b : Lˣ}
    (hconj : IsConj (mulLeftLinearEquiv F a) (mulLeftLinearEquiv F b)) :
    Polynomial.aeval (b : L) (minpoly F (a : L)) = 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hlhs : Algebra.lmul F L (Polynomial.aeval (b : L) (minpoly F (a : L))) =
      Polynomial.aeval (mulLeftLinearEquiv F b).toLinearMap (minpoly F (a : L)) := by
    rw [toLinearMap_mulLeftLinearEquiv F b, Polynomial.aeval_algHom_apply]
  have hconj_lin : (mulLeftLinearEquiv F b).toLinearMap =
      LinearEquiv.conjAlgEquiv F c (mulLeftLinearEquiv F a).toLinearMap := by
    ext v; simpa [LinearEquiv.conjAlgEquiv] using (DFunLike.congr_fun hc v).symm
  rw [hconj_lin, Polynomial.aeval_algHom_apply, toLinearMap_mulLeftLinearEquiv,
    Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, map_zero] at hlhs
  simpa using LinearMap.congr_fun hlhs 1

/-- Coprime prime-order conjugacy intersection bound: if $y \in \mathrm{Sin}(L/F)$ has prime order
$r \nmid [L : F]$, then $|y^{\mathrm{GL}_F(L)} \cap (\mathrm{Sin}(L/F) \rtimes \langle \varphi
\rangle)| \le [L : F]$. -/
theorem natCard_conj_inter_linearSingerNormalizer_le {y : L ≃ₗ[F] L} (hy : y ∈ linearSinger F L)
    {r : ℕ} (hr : r.Prime) (hord : orderOf y = r) (hrn : ¬ r ∣ Module.finrank F L) :
    Nat.card {z : L ≃ₗ[F] L // IsConj y z ∧ z ∈ linearSingerNormalizer F L} ≤
      Module.finrank F L := by
  classical
  have : NeZero (Module.finrank F L) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
  obtain ⟨a, rfl⟩ := hy
  let π := SemidirectProduct.rightHom.comp (linearSingerNormalizerMulEquiv F L).toMonoidHom
  have hcard_C : Nat.card (Multiplicative (ZMod (Module.finrank F L))) = Module.finrank F L := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have hmem_singer : ∀ z : {z : L ≃ₗ[F] L // IsConj (mulLeftLinearEquiv F a) z ∧
      z ∈ linearSingerNormalizer F L}, z.val ∈ linearSinger F L := fun z ↦ by
    have hord_z : orderOf (⟨z.val, z.property.2⟩ : linearSingerNormalizer F L) = r := by
      rw [Subgroup.orderOf_mk]; obtain ⟨c, hc⟩ := isConj_iff.mp z.property.1; rw [← hc]
      simpa [MulAut.conj_apply] using ((MulAut.conj c).orderOf_eq (mulLeftLinearEquiv F a)).trans
        hord
    have hker : (linearSingerNormalizerMulEquiv F L ⟨z.val, z.property.2⟩).right = 1 :=
      PaperLib.SemilinearGroup.mem_ker_of_coprime_orderOf π
        (by rw [hord_z, hcard_C]; exact hr.coprime_iff_not_dvd.mpr hrn)
    refine ⟨(linearSingerNormalizerMulEquiv F L ⟨z.val, z.property.2⟩).left, ?_⟩
    ext v
    have hv := DFunLike.congr_fun (congrArg Subtype.val
      ((linearSingerNormalizerMulEquiv F L).symm_apply_apply ⟨z.val, z.property.2⟩)) v
    rw [coe_linearSingerNormalizerMulEquiv_symm_apply, hker] at hv; simpa using hv
  let p : Polynomial L := (minpoly F (a : L)).map (algebraMap F L)
  have hp_ne : p ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (a : L)))
  let f : {z : L ≃ₗ[F] L // IsConj (mulLeftLinearEquiv F a) z ∧ z ∈ linearSingerNormalizer F L} →
      {x : L // x ∈ p.roots.toFinset} := fun z ↦
    ⟨((hmem_singer z).choose : L), by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap]
      exact minpoly_aeval_eq_zero_of_isConj
          (by rw [(hmem_singer z).choose_spec]; exact z.property.1)⟩
  have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ Subtype.ext <| by
    rw [← (hmem_singer z₁).choose_spec, ← (hmem_singer z₂).choose_spec,
      Units.ext (congrArg Subtype.val h)]
  calc Nat.card {z : L ≃ₗ[F] L // IsConj (mulLeftLinearEquiv F a) z ∧
          z ∈ linearSingerNormalizer F L}
      ≤ Nat.card {x : L // x ∈ p.roots.toFinset} := Nat.card_le_card_of_injective f hf_inj
    _ = p.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = (minpoly F (a : L)).natDegree :=
        Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective _
    _ ≤ Module.finrank F L := by
        rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (a : L))]
        exact Submodule.finrank_le (IntermediateField.adjoin F ({(a : L)} : Set L)).toSubmodule

end CoprimeConjugacyBound

section ReducibilityToScalar

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Sharp reducibility characterization: `SingerCycle.mulLeftLinearEquiv` $F\ a$ is reducible as an
$F$-linear endomorphism of $L$ if and only if `Algebra.adjoin F {a} < ⊤`. -/
theorem isReducible_mulLeft_iff_adjoin_lt_top (a : Lˣ) :
    ¬ PaperLib.SemilinearGroup.IsIrreducibleEnd (mulLeftLinearEquiv F a).toLinearMap ↔
      Algebra.adjoin F ({(a : L)} : Set L) < ⊤ := by
  constructor
  · intro hred
    rw [PaperLib.SemilinearGroup.isIrreducibleEnd_iff] at hred
    refine lt_of_le_of_ne le_top fun htop ↦ hred fun W hW ↦ (eq_or_ne W ⊥).imp_right fun hbot ↦ ?_
    obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have haeval : ∀ p : Polynomial F, Polynomial.aeval (a : L) p * v₀ ∈ W := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add, add_mul]; exact W.add_mem hp hq
      | monomial n c =>
        rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          smul_mul_assoc]
        refine W.smul_mem c ?_
        induction n with
        | zero => simpa using hv₀_mem
        | succ n ihn => rw [pow_succ', mul_assoc]; exact hW _ ihn
    rw [eq_top_iff]; intro w _
    have hmem : w * v₀⁻¹ ∈ Algebra.adjoin F ({(a : L)} : Set L) := by rw [htop]; trivial
    obtain ⟨p, hp⟩ := Algebra.adjoin_singleton_eq_range_aeval F (a : L) ▸ hmem
    rw [show w = Polynomial.aeval (a : L) p * v₀ by
      rw [show Polynomial.aeval (a : L) p = w * v₀⁻¹ from hp, inv_mul_cancel_right₀ hv₀_ne]]
    exact haeval p
  · intro hlt hirr
    let W := (Algebra.adjoin F ({(a : L)} : Set L)).toSubmodule
    rcases (PaperLib.SemilinearGroup.isIrreducibleEnd_iff _).mp hirr W
        (fun _ hv ↦ Subalgebra.mul_mem _ (Algebra.subset_adjoin rfl) hv) with hbot | htop
    · have h1 : (1 : L) ∈ W := Subalgebra.one_mem _
      rw [hbot] at h1; exact one_ne_zero h1
    · exact hlt.ne (le_antisymm le_top fun x _ ↦ by
        have hx : x ∈ W := by rw [htop]; trivial
        exact hx)

/-- If $g \in \mathrm{Sin}(L/F)$ stabilizes a $1$-dimensional $F$-subspace of $L$, then $g$ is a
scalar automorphism of $L / F$. -/
theorem mem_scalar_of_exists_finrank_one_invt {g : L ≃ₗ[F] L} (hg : g ∈ linearSinger F L)
    (h1 : ∃ W : Submodule F L, Module.finrank F W = 1 ∧ ∀ v ∈ W, g v ∈ W) :
    g ∈ scalarLinearEquivSubgroup F L := by
  obtain ⟨a, rfl⟩ := hg; obtain ⟨W, hdim, hinv⟩ := h1
  have hne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hW_eq : Submodule.span F ({v} : Set L) = W := by
    have : FiniteDimensional F W := Module.finite_of_finrank_eq_succ hdim
    exact Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem))
      ((finrank_span_singleton hv_ne).trans hdim.symm)
  obtain ⟨α, hα⟩ :=
    PaperLib.SemilinearGroup.exists_smul_eq_of_mem_semilinearMulSubgroup_of_mem_span
      (PaperLib.SemilinearGroup.semilinearMulHom_mem_semilinearMulSubgroup a) hv_ne
      (by
        simpa [PaperLib.SemilinearGroup.semilinearMulHom_apply] using
          hW_eq.symm ▸ hinv v hv_mem)
  exact ⟨Units.mk0 α fun h0 ↦ a.ne_zero (by simpa [h0] using hα 1),
    by ext x; simpa using (hα x).symm⟩

/-- If $[L : F]$ is prime and $g \in \mathrm{Sin}(L/F)$ acts reducibly on $L$, then $g$ is a scalar
automorphism of $L / F$. -/
theorem mem_scalar_of_isReducible_of_prime {g : L ≃ₗ[F] L} (hg : g ∈ linearSinger F L)
    (hp : (Module.finrank F L).Prime)
    (hred : ¬ PaperLib.SemilinearGroup.IsIrreducibleEnd g.toLinearMap) :
    g ∈ scalarLinearEquivSubgroup F L := by
  have : FiniteDimensional F L := Module.finite_of_finrank_pos hp.pos
  obtain ⟨a, rfl⟩ := hg
  have hlt := (isReducible_mulLeft_iff_adjoin_lt_top a).mp hred
  let K := IntermediateField.adjoin F ({(a : L)} : Set L)
  have hK_alg : K.toSubalgebra = Algebra.adjoin F ({(a : L)} : Set L) :=
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (a : L)).isAlgebraic
  rcases (Nat.dvd_prime hp).mp ⟨Module.finrank K L, (Module.finrank_mul_finrank F K L).symm⟩ with
    hK1 | hKn
  · have hmem : (a : L) ∈ K := IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
    rw [IntermediateField.finrank_eq_one_iff.mp hK1, IntermediateField.mem_bot] at hmem
    obtain ⟨α, hα⟩ := hmem
    exact ⟨Units.mk0 α fun h0 ↦ a.ne_zero (by rw [← hα, h0, map_zero]),
      by ext x; simp [Algebra.smul_def, hα]⟩
  · refine False.elim (hlt.ne (le_antisymm le_top fun x _ ↦ ?_))
    have htop_sub : K.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hKn
    have hx : x ∈ K.toSubmodule := by rw [htop_sub]; trivial
    rwa [← hK_alg]

/-- Sharpness counterexample: over $F = \mathbb{F}_2$ and $L = \mathrm{GF}(16)$ (of composite
degree $4$), there exists a reducible non-scalar element in `SingerCycle.linearSinger` $F\ L$. -/
theorem exists_reducible_nonscalar_linearSinger_four_two :
    ∃ g ∈ linearSinger (ZMod 2) (GaloisField 2 4),
      ¬ PaperLib.SemilinearGroup.IsIrreducibleEnd g.toLinearMap ∧
        g ∉ scalarLinearEquivSubgroup (ZMod 2) (GaloisField 2 4) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfinrank : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  obtain ⟨θ, hθ⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hθ_ord : orderOf θ = 15 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ, Nat.card_units,
      GaloisField.card 2 4 (by decide)]; rfl
  let a : (GaloisField 2 4)ˣ := θ ^ 5
  have ha_ne1 : a ≠ 1 := fun h1 ↦ by
    have : 15 ∣ 5 := hθ_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1; omega
  have ha_pow3 : (a : GaloisField 2 4) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, show a ^ 3 = 1 by
      change (θ ^ 5) ^ 3 = 1; rw [← pow_mul, show 5 * 3 = 15 by rfl, ← hθ_ord, pow_orderOf_eq_one]]
    rfl
  refine ⟨mulLeftLinearEquiv (ZMod 2) a, mulLeftLinearEquiv_mem_linearSinger a, ?_, ?_⟩
  · rw [isReducible_mulLeft_iff_adjoin_lt_top]
    have hK_alg := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral (R := ZMod 2) (a : GaloisField 2 4)).isAlgebraic
    have hdeg : (minpoly (ZMod 2) (a : GaloisField 2 4)).natDegree ≤ 3 :=
      (Polynomial.natDegree_le_of_dvd (minpoly.dvd (ZMod 2) (a : GaloisField 2 4)
        (p := (Polynomial.X ^ 3 - 1 : Polynomial (ZMod 2))) (by simp [ha_pow3])) (fun h ↦ by
          have := congrArg (fun p ↦ p.coeff 3) h; simp [Polynomial.coeff_one] at this)).trans
        (by compute_degree!)
    refine lt_of_le_of_ne le_top fun htop ↦ ?_
    have hsub : (IntermediateField.adjoin (ZMod 2) {(a : GaloisField 2 4)}).toSubmodule = ⊤ :=
      Submodule.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ hK_alg.symm ▸ (htop ▸ trivial)⟩
    have h4 : Module.finrank (ZMod 2) (IntermediateField.adjoin (ZMod 2)
        {(a : GaloisField 2 4)}) = 4 := calc
      _ = Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (GaloisField 2 4)) := by
            rw [← hsub]; rfl
      _ = 4 := by rw [finrank_top, hfinrank]
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)] at h4; omega
  · rintro ⟨c, hc⟩; rw [Subsingleton.elim c 1, map_one] at hc
    exact ha_ne1 (mulLeftLinearEquiv_injective (ZMod 2) (hc.symm.trans (map_one _).symm))

end ReducibilityToScalar

end SingerCycle
