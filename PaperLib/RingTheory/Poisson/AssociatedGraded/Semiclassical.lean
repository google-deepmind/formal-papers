module

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic

/-!
# Graded Poisson Brackets and the Associated Graded Semiclassical Bracket

Building on `PaperLib.RingTheory.Poisson.AssociatedGraded.Basic` and
`PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra`, this module defines graded Poisson
brackets of homogeneous degree `-d` (`LinearMap.IsGradedPoissonBracket`) and constructs the unique
semiclassical Poisson bracket `Algebra.Filtration.semiclassicalBracket` on `AssociatedGraded F` for
any filtered `R`-algebra with `HasCommutatorDegree F d` (`1 ≤ d`), proving its Poisson axioms,
grading, uniqueness from symbols, and functoriality under `mapAssociatedGraded`.

## Main declarations

- `LinearMap.IsGradedPoissonBracket`, `LinearMap.isGradedPoissonBracket_iff`.
- `Algebra.Filtration.semiclassicalHomogeneous`, `Algebra.Filtration.semiclassicalBracket`,
  `Algebra.Filtration.semiclassicalBracket_def`, `Algebra.Filtration.semiclassicalBracket_symbol`,
  `Algebra.Filtration.semiclassicalBracket_symbol_of_lt`,
  `Algebra.Filtration.semiclassicalBracket_symbol_of_le`.
- `Algebra.Filtration.isPoissonBracket_semiclassicalBracket`,
  `Algebra.Filtration.isGradedPoissonBracket_semiclassicalBracket`,
  `Algebra.Filtration.eq_semiclassicalBracket_of_symbol`,
  `Algebra.Filtration.existsUnique_semiclassicalBracket`,
  `Algebra.Filtration.isPoissonAlgHom_mapAssociatedGraded`.
-/

public section

open scoped DirectSum

namespace LinearMap

/-- An `R`-bilinear Poisson bracket `B` on a commutative `ℕ`-graded `R`-algebra `⨁ n, G n` is
graded of homogeneous degree `-d` (`1 ≤ d`) if homogeneous brackets vanish for `i + j < d` and land
in degree `i + j - d` for `d ≤ i + j`. -/
def IsGradedPoissonBracket {R : Type*} [CommRing R] {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)] [DirectSum.GCommRing G]
    [instGA : @DirectSum.GAlgebra ℕ R G _ _ _ _
      (@DirectSum.GRing.toGSemiring ℕ G _ _ DirectSum.GCommRing.toGRing)]
    (B : (⨁ n, G n) →ₗ[R] (⨁ n, G n) →ₗ[R] (⨁ n, G n)) (d : ℕ) : Prop :=
  1 ≤ d ∧
    @IsPoissonBracket R (⨁ n, G n) _ inferInstance
      (@DirectSum.instAlgebra ℕ R G _ _ _ _
        (@DirectSum.GRing.toGSemiring ℕ G _ _ DirectSum.GCommRing.toGRing) instGA inferInstance) B ∧
    ∀ (i j : ℕ) (u : G i) (v : G j),
      (i + j < d → B (DirectSum.lof R ℕ G i u) (DirectSum.lof R ℕ G j v) = 0) ∧
        (d ≤ i + j → B (DirectSum.lof R ℕ G i u) (DirectSum.lof R ℕ G j v) ∈
          LinearMap.range (DirectSum.lof R ℕ G (i + j - d)))

/-- Characterization of `LinearMap.IsGradedPoissonBracket B d` in terms of `1 ≤ d`,
`LinearMap.IsPoissonBracket B`, and the homogeneous degree-`-d` condition. -/
@[grind =]
theorem isGradedPoissonBracket_iff {R : Type*} [CommRing R] {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module R (G n)] [DirectSum.GCommRing G]
    [instGA : @DirectSum.GAlgebra ℕ R G _ _ _ _
      (@DirectSum.GRing.toGSemiring ℕ G _ _ DirectSum.GCommRing.toGRing)]
    (B : (⨁ n, G n) →ₗ[R] (⨁ n, G n) →ₗ[R] (⨁ n, G n)) (d : ℕ) :
    B.IsGradedPoissonBracket d ↔
      1 ≤ d ∧
        @IsPoissonBracket R (⨁ n, G n) _ inferInstance
          (@DirectSum.instAlgebra ℕ R G _ _ _ _
            (@DirectSum.GRing.toGSemiring ℕ G _ _ DirectSum.GCommRing.toGRing)
            instGA inferInstance) B ∧
        ∀ (i j : ℕ) (u : G i) (v : G j),
          (i + j < d → B (DirectSum.lof R ℕ G i u) (DirectSum.lof R ℕ G j v) = 0) ∧
            (d ≤ i + j → B (DirectSum.lof R ℕ G i u) (DirectSum.lof R ℕ G j v) ∈
              LinearMap.range (DirectSum.lof R ℕ G (i + j - d))) := Iff.rfl
end LinearMap

namespace Algebra.Filtration

/-! ### Associated graded semiclassical Poisson bracket -/
section SemiclassicalBracket
variable {R A B : Type*} [CommRing R] [Ring A] [_root_.Algebra R A] [Ring B] [_root_.Algebra R B]

@[elab_as_elim]
private lemma symbol_induction {F : ℕ → Submodule R A} {motive : AssociatedGraded F → Prop}
    (u : AssociatedGraded F) (zero : motive 0)
    (of : ∀ (n : ℕ) (x : F n), motive (symbol F n x))
    (add : ∀ u v, motive u → motive v → motive (u + v)) : motive u := by
  induction u using DirectSum.induction_on with
  | zero => exact zero
  | of n a => obtain ⟨x, rfl⟩ := principalSymbol_surjective F n a; exact of n x
  | add _ _ ih₁ ih₂ => exact add _ _ ih₁ ih₂

private lemma linearMap_ext_symbol {F : ℕ → Submodule R A} {M : Type*} [AddCommGroup M]
    [Module R M] {f g : AssociatedGraded F →ₗ[R] M}
    (h : ∀ (n : ℕ) (x : F n), f (symbol F n x) = g (symbol F n x)) : f = g :=
  DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by
    obtain ⟨x, rfl⟩ := principalSymbol_surjective F n u
    exact h n x

private lemma symbol_congr_deg {F : ℕ → Submodule R A} {m n : ℕ} (h : m = n) {a b : A}
    (ha : a ∈ F m) (hb : b ∈ F n) (hab : a = b) : symbol F m ⟨a, ha⟩ = symbol F n ⟨b, hb⟩ := by
  subst h; subst hab; rfl

private noncomputable def semiclassicalPreBracket {F : ℕ → Submodule R A} {d : ℕ}
    (hd : HasCommutatorDegree F d) (i j : ℕ) :
    F i →ₗ[R] F j →ₗ[R] AssociatedGraded F :=
  if hij : i + j < d then 0
  else
    { toFun := fun x ↦
        { toFun := fun y ↦ symbol F (i + j - d)
            ⟨x.val * y.val -
                y.val * x.val, hd.commutator_mem_of_le x.property y.property (Nat.le_of_not_lt hij)⟩
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add]; refine congrArg (symbol F (i + j - d)) (Subtype.ext ?_)
            simp only [Submodule.coe_add, mul_add, add_mul]; abel
          map_smul' := fun r y ↦ by
            rw [← map_smul]; refine congrArg (symbol F (i + j - d)) (Subtype.ext ?_)
            simp only [RingHom.id_apply, SetLike.val_smul, mul_smul_comm, smul_mul_assoc,
              smul_sub] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ← map_add]
        refine congrArg (symbol F (i + j - d)) (Subtype.ext ?_)
        simp only [Submodule.coe_add, add_mul, mul_add]; abel
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, ← map_smul]
        refine congrArg (symbol F (i + j - d)) (Subtype.ext ?_)
        simp only [RingHom.id_apply, SetLike.val_smul, smul_mul_assoc, mul_smul_comm, smul_sub] }

private lemma commutator_mem_prev_left {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) {a b : A} (ha : a ∈ prev F i) (hb : b ∈ F j) (hij : d ≤ i + j) :
    a * b - b * a ∈ prev F (i + j - d) := by
  cases i with
  | zero => rw [prev_zero, Submodule.mem_bot] at ha; simp [ha]
  | succ i =>
    rw [prev_succ] at ha
    by_cases hlt : i + j < d
    · rw [hd.commutator_eq_zero_of_lt ha hb hlt]; exact zero_mem _
    · have hsub : i + 1 + j - d = (i + j - d) + 1 := by omega
      rw [hsub, prev_succ]; exact hd.commutator_mem_of_le ha hb (Nat.le_of_not_lt hlt)

private lemma semiclassicalPreBracket_ker_left {F : ℕ → Submodule R A} {d : ℕ}
    (hd : HasCommutatorDegree F d) (i j : ℕ) :
    (prev F i).comap (F i).subtype ≤ (semiclassicalPreBracket hd i j).ker :=
  fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
    rw [semiclassicalPreBracket]; split_ifs with hij
    · rfl
    · simpa only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, symbol_eq_zero_iff,
        Submodule.subtype_apply] using
        commutator_mem_prev_left hd hx y.property (Nat.le_of_not_lt hij)

private lemma semiclassicalPreBracket_ker_right {F : ℕ → Submodule R A} {d : ℕ}
    (hd : HasCommutatorDegree F d) (i j : ℕ) :
    (prev F j).comap (F j).subtype ≤ (semiclassicalPreBracket hd i j).flip.ker :=
  fun y hy ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by
    rw [LinearMap.flip_apply, semiclassicalPreBracket]; split_ifs with hij
    · rfl
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, symbol_eq_zero_iff]
      have hneg : x.val * y.val - y.val * x.val = -(y.val * x.val - x.val * y.val) := by abel
      change x.val * y.val - y.val * x.val ∈ prev F (i + j - d)
      rw [hneg, neg_mem_iff, Nat.add_comm i j]
      exact commutator_mem_prev_left hd hy x.property (by omega)

/-- Homogeneous degree-`-d` semiclassical bracket on graded pieces. -/
noncomputable def semiclassicalHomogeneous {F : ℕ → Submodule R A} {d : ℕ}
    (hd : HasCommutatorDegree F d) (i j : ℕ) :
    GradedPiece F i →ₗ[R] GradedPiece F j →ₗ[R] AssociatedGraded F :=
  LinearMap.liftQ₂ (R := R) (R₂ := R) (S := R) (S₂ := R)
    ((prev F i).comap (F i).subtype) ((prev F j).comap (F j).subtype)
    (semiclassicalPreBracket hd i j)
    (semiclassicalPreBracket_ker_left hd i j) (semiclassicalPreBracket_ker_right hd i j)

/-- Evaluation of `semiclassicalHomogeneous hd i j` on principal symbols `principalSymbol F i x`
and `principalSymbol F j y`. -/
theorem semiclassicalHomogeneous_principalSymbol {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) (x : F i) (y : F j) :
    semiclassicalHomogeneous hd i j (principalSymbol F i x) (principalSymbol F j y) =
      if hij : i + j < d then 0
      else symbol F (i + j - d)
        ⟨x.val * y.val -
            y.val * x.val, hd.commutator_mem_of_le x.property y.property
                (Nat.le_of_not_lt hij)⟩ := by
  rw [semiclassicalHomogeneous]
  change (semiclassicalPreBracket hd i j).liftQ₂ _ _ _ _ (Submodule.Quotient.mk x)
    (Submodule.Quotient.mk y) = _
  rw [LinearMap.liftQ₂_mk, semiclassicalPreBracket]
  split_ifs <;> rfl

/-- Associated graded semiclassical `R`-bilinear Poisson bracket of homogeneous degree `-d` induced
by `hd : HasCommutatorDegree F d`. -/
noncomputable def semiclassicalBracket {F : ℕ → Submodule R A} {d : ℕ}
    (hd : HasCommutatorDegree F d) :
    AssociatedGraded F →ₗ[R] AssociatedGraded F →ₗ[R] AssociatedGraded F :=
  DirectSum.toModule R ℕ _ fun i ↦
    (DirectSum.toModule R ℕ _ fun j ↦ (semiclassicalHomogeneous hd i j).flip).flip

/-- Evaluation of `semiclassicalBracket hd` on homogeneous `DirectSum.lof` elements equals
`semiclassicalHomogeneous hd`. -/
theorem semiclassicalBracket_def {F : ℕ → Submodule R A} {d : ℕ}
    (hd : HasCommutatorDegree F d) (i j : ℕ) (u : GradedPiece F i) (v : GradedPiece F j) :
    semiclassicalBracket hd (DirectSum.lof R ℕ (GradedPiece F) i u)
        (DirectSum.lof R ℕ (GradedPiece F) j v) =
      semiclassicalHomogeneous hd i j u v := by
  simp [semiclassicalBracket]

/-- Piecewise symbol formula for `Algebra.Filtration.semiclassicalBracket`. -/
theorem semiclassicalBracket_symbol {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) (x : F i) (y : F j) :
    semiclassicalBracket hd (symbol F i x) (symbol F j y) =
      if hij : i + j < d then 0
      else symbol F (i + j - d)
        ⟨x.val * y.val -
            y.val * x.val, hd.commutator_mem_of_le x.property y.property
                (Nat.le_of_not_lt hij)⟩ := by
  rw [symbol_def, symbol_def, LinearMap.comp_apply, LinearMap.comp_apply,
    semiclassicalBracket_def, semiclassicalHomogeneous_principalSymbol]

/-- When `i + j < d`, `semiclassicalBracket hd` vanishes on `symbol F i x` and `symbol F j y`. -/
@[simp, grind =]
theorem semiclassicalBracket_symbol_of_lt {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) (x : F i) (y : F j) (hij : i + j < d) :
    semiclassicalBracket hd (symbol F i x) (symbol F j y) = 0 := by
  rw [semiclassicalBracket_symbol]; simp [hij]

/-- When `d ≤ i + j`, `semiclassicalBracket hd` sends `symbol F i x` and `symbol F j y` to the
degree-`(i + j - d)` symbol of the commutator `[x, y]`. -/
@[simp, grind =]
theorem semiclassicalBracket_symbol_of_le {F : ℕ → Submodule R A} {d i j : ℕ}
    (hd : HasCommutatorDegree F d) (x : F i) (y : F j) (hij : d ≤ i + j) :
    semiclassicalBracket hd (symbol F i x) (symbol F j y) =
      symbol F (i + j - d) ⟨x.val * y.val -
          y.val * x.val, hd.commutator_mem_of_le x.property y.property hij⟩ := by
  have hnot : ¬ i + j < d := not_lt_of_ge hij
  rw [semiclassicalBracket_symbol]; simp [hnot]

private lemma trilinear_jacobi_add {M : Type*} [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] M) (u₁ u₂ v w : M)
    (h₁ : B u₁ (B v w) + B v (B w u₁) + B w (B u₁ v) = 0)
    (h₂ : B u₂ (B v w) + B v (B w u₂) + B w (B u₂ v) = 0) :
    B (u₁ + u₂) (B v w) + B v (B w (u₁ + u₂)) + B w (B (u₁ + u₂) v) = 0 := by
  simp only [map_add, LinearMap.add_apply]
  calc _ = (B u₁ (B v w) + B v (B w u₁) + B w (B u₁ v)) +
      (B u₂ (B v w) + B v (B w u₂) + B w (B u₂ v)) := by abel
    _ = 0 := by rw [h₁, h₂, add_zero]

section PoissonProperties
variable {F : ℕ → Submodule R A} [IsRingFiltration F (prev F)] {d : ℕ}

private lemma apply_semiclassicalBracket_symbol (hd : HasCommutatorDegree F d) {i j m : ℕ}
    (x : F i) (y : F j) {gA : A → A} {gG : AssociatedGraded F → AssociatedGraded F}
    (hgA0 : gA 0 = 0) (hgG0 : gG 0 = 0)
    (hmem : d ≤ i + j → gA (x.val * y.val - y.val * x.val) ∈ F m)
    (heq : ∀ (hij : d ≤ i + j),
      gG (symbol F (i +
          j - d) ⟨x.val * y.val -
              y.val * x.val, hd.commutator_mem_of_le x.property y.property hij⟩) =
        symbol F m ⟨gA (x.val * y.val - y.val * x.val), hmem hij⟩) :
    ∃ h : gA (x.val * y.val - y.val * x.val) ∈ F m,
      gG (semiclassicalBracket hd (symbol F i x) (symbol F j y)) =
        symbol F m ⟨gA (x.val * y.val - y.val * x.val), h⟩ := by
  by_cases hij : i + j < d
  · have h0 : gA (x.val * y.val - y.val * x.val) = 0 := by
      rw [hd.commutator_eq_zero_of_lt x.property y.property hij, hgA0]
    refine ⟨by rw [h0]; exact zero_mem _, ?_⟩
    rw [semiclassicalBracket_symbol_of_lt hd x y hij, hgG0]
    symm; rw [symbol_eq_zero_iff]
    exact show gA (x.val * y.val - y.val * x.val) ∈ _ by rw [h0]; exact zero_mem _
  · have hle := Nat.le_of_not_lt hij
    exact ⟨hmem hle, by rw [semiclassicalBracket_symbol_of_le hd x y hle, heq hle]⟩

private lemma semiclassicalBracket_skew (hd : HasCommutatorDegree F d) (u v : AssociatedGraded F) :
    semiclassicalBracket hd u v + semiclassicalBracket hd v u = 0 := by
  refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp) (fun j y ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, ih₁, ih₂, add_zero]))
    (fun _ _ ih₁ ih₂ ↦ by
      simp only [map_add, LinearMap.add_apply]; rw [add_add_add_comm, ih₁, ih₂, add_zero])
  by_cases hij : i + j < d
  · rw [semiclassicalBracket_symbol_of_lt hd x y hij,
      semiclassicalBracket_symbol_of_lt hd y x (by omega), add_zero]
  · have hdeg : j + i - d = i + j - d := by omega
    rw [semiclassicalBracket_symbol_of_le hd x y (Nat.le_of_not_lt hij),
      semiclassicalBracket_symbol_of_le hd y x (by omega),
      symbol_congr_deg hdeg _ (hdeg ▸ hd.commutator_mem_of_le y.property x.property (by omega)) rfl,
      ← map_add, symbol_eq_zero_iff]
    have h0 : (x.val * y.val - y.val * x.val) + (y.val * x.val - x.val * y.val) = 0 := by abel
    change (x.val * y.val - y.val * x.val) + (y.val * x.val - x.val * y.val) ∈ _
    rw [h0]; exact zero_mem _

/-- `semiclassicalBracket hd` is an algebraic Poisson bracket on `AssociatedGraded F`. -/
theorem isPoissonBracket_semiclassicalBracket (hd : HasCommutatorDegree F d) :
    @LinearMap.IsPoissonBracket R (AssociatedGraded F) _ hd.commRingAssociatedGraded inferInstance
      (semiclassicalBracket hd) := by
  let _ : IsAlmostCommutative F := hd.isAlmostCommutative
  let B := semiclassicalBracket hd
  have hcyc : ∀ p q r : AssociatedGraded F,
      B p (B q r) + B q (B r p) + B r (B p q) = B q (B r p) + B r (B p q) + B p (B q r) :=
    fun _ _ _ ↦ by abel
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun u ↦ ?_, fun u v w ↦ ?_, fun u v w ↦ ?_⟩
  · refine symbol_induction u (by simp) (fun i x ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
    · rw [semiclassicalBracket_symbol]; split_ifs
      · rfl
      · rw [symbol_eq_zero_iff]; simp
    · simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂, zero_add, add_zero, add_comm]
      exact semiclassicalBracket_skew hd u₁ u₂
  · refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp)
      (fun j y ↦ symbol_induction w (by simp) (fun k z ↦ ?_)
        (fun w₁ w₂ ih₁ ih₂ ↦ by
          rw [hcyc, hcyc _ (w₁ + w₂) _]
          exact trilinear_jacobi_add B w₁ w₂ _ _
            (by rw [← hcyc, ← hcyc]; exact ih₁) (by rw [← hcyc, ← hcyc]; exact ih₂)))
      (fun v₁ v₂ ih₁ ih₂ ↦ by
        rw [hcyc _ (v₁ + v₂) w]
        exact trilinear_jacobi_add B v₁ v₂ w _ (hcyc _ v₁ w ▸ ih₁) (hcyc _ v₂ w ▸ ih₂)))
      (fun u₁ u₂ ih₁ ih₂ ↦ trilinear_jacobi_add B u₁ u₂ v w ih₁ ih₂)
    by_cases h2 : i + j + k < 2 * d
    · have hterm : ∀ {m₁ m₂ m₃ : ℕ} (p : F m₁) (q : F m₂) (r : F m₃), m₁ + m₂ + m₃ < 2 * d →
          B (symbol F m₁ p) (B (symbol F m₂ q) (symbol F m₃ r)) = 0 := by
        intro m₁ m₂ m₃ p q r hlt
        by_cases hqr : m₂ + m₃ < d
        · rw [semiclassicalBracket_symbol_of_lt hd q r hqr, map_zero]
        · rw [semiclassicalBracket_symbol_of_le hd q r (Nat.le_of_not_lt hqr),
            semiclassicalBracket_symbol_of_lt hd p _ (by omega)]
      rw [hterm x y z h2, hterm y z x (by omega), hterm z x y (by omega), add_zero, add_zero]
    · have hiter : ∀ {m₁ m₂ m₃ : ℕ} (p : F m₁) (q : F m₂) (r : F m₃),
          m₁ + m₂ + m₃ = i + j + k →
          ∃ h : p.val * (q.val * r.val - r.val * q.val) - (q.val * r.val - r.val * q.val) * p.val ∈
              F (i + j + k - 2 * d),
            B (symbol F m₁ p) (B (symbol F m₂ q) (symbol F m₃ r)) =
              symbol F (i + j + k - 2 * d) ⟨_, h⟩ := fun {m₁ m₂ m₃} p q r hsum ↦
        apply_semiclassicalBracket_symbol hd q r (gA := fun w ↦ p.val * w - w * p.val)
          (gG := B (symbol F m₁ p)) (by simp) (map_zero _)
          (fun hqr ↦ (by omega : m₁ + (m₂ + m₃ - d) - d = i + j + k - 2 * d) ▸
            hd.commutator_mem_of_le p.property
                (hd.commutator_mem_of_le q.property r.property hqr) (by omega))
          (fun _ ↦ by
            rw [semiclassicalBracket_symbol_of_le hd p _ (by omega)]
            exact symbol_congr_deg (by omega) _ _ rfl)
      obtain ⟨h₁, eq₁⟩ := hiter x y z rfl
      obtain ⟨h₂, eq₂⟩ := hiter y z x (by omega)
      obtain ⟨h₃, eq₃⟩ := hiter z x y (by omega)
      rw [eq₁, eq₂, eq₃, ← map_add, ← map_add, symbol_eq_zero_iff]
      have hjac : (x.val * (y.val * z.val - z.val * y.val) - (y.val * z.val -
          z.val * y.val) * x.val) +
          (y.val * (z.val * x.val - x.val * z.val) - (z.val * x.val - x.val * z.val) * y.val) +
          (z.val * (x.val * y.val - y.val * x.val) - (x.val * y.val - y.val * x.val) * z.val) =
              0 := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
      change _ + _ + _ ∈ _
      rw [hjac]; exact zero_mem _
  · refine symbol_induction u (by simp) (fun i x ↦ symbol_induction v (by simp)
      (fun j y ↦ symbol_induction w (by simp) (fun k z ↦ ?_)
        (fun _ _ ih₁ ih₂ ↦ by simp only [mul_add, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]; abel))
      (fun _ _ ih₁ ih₂ ↦ by simp only [add_mul, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]; abel))
      (fun _ _ ih₁ ih₂ ↦ by
        simp only [map_add, LinearMap.add_apply, add_mul, mul_add] at ih₁ ih₂ ⊢
        rw [ih₁, ih₂]; abel)
    rw [symbol_mul_symbol]
    by_cases hijk : i + j + k < d
    · rw [semiclassicalBracket_symbol_of_lt hd x _ (by omega),
        semiclassicalBracket_symbol_of_lt hd x y (by omega),
        semiclassicalBracket_symbol_of_lt hd x z (by omega), zero_mul, mul_zero, add_zero]
    · obtain ⟨_, eq₁⟩ := apply_semiclassicalBracket_symbol hd x y (gA := (· * z.val))
        (gG := (· * symbol F k z)) (zero_mul z.val) (zero_mul _)
        (fun hij ↦ (by omega : (i + j - d) + k = i + j + k - d) ▸
          SetLike.mul_mem_graded (hd.commutator_mem_of_le x.property y.property hij) z.property)
        (fun _ ↦ by rw [symbol_mul_symbol]; exact symbol_congr_deg (by omega) _ _ rfl)
      obtain ⟨_, eq₂⟩ := apply_semiclassicalBracket_symbol hd x z (gA := (y.val * ·))
        (gG := (symbol F j y * ·)) (mul_zero y.val) (mul_zero _)
        (fun hik ↦ (by omega : j + (i + k - d) = i + j + k - d) ▸
          SetLike.mul_mem_graded y.property (hd.commutator_mem_of_le x.property z.property hik))
        (fun _ ↦ by rw [symbol_mul_symbol]; exact symbol_congr_deg (by omega) _ _ rfl)
      rw [eq₁, eq₂, ← map_add,
        semiclassicalBracket_symbol_of_le hd x ⟨y.val * z.val, SetLike.mul_mem_graded y.property
            z.property⟩
          (by omega)]
      refine symbol_congr_deg (by omega) _ _ ?_
      simp only [mul_sub, sub_mul, mul_assoc]; abel

/-- `semiclassicalBracket hd` is a graded Poisson bracket of homogeneous degree `-d` on
`AssociatedGraded F`. -/
theorem isGradedPoissonBracket_semiclassicalBracket (hd : HasCommutatorDegree F d) :
    @LinearMap.IsGradedPoissonBracket R _ (GradedPiece F) _ _ hd.gCommRing
      inferInstance (semiclassicalBracket hd) d := by
  let _ : IsAlmostCommutative F := hd.isAlmostCommutative
  rw [LinearMap.isGradedPoissonBracket_iff]
  refine ⟨hd.one_le, isPoissonBracket_semiclassicalBracket hd, fun i j u v ↦ ?_⟩
  obtain ⟨x, rfl⟩ := principalSymbol_surjective F i u
  obtain ⟨y, rfl⟩ := principalSymbol_surjective F j v
  simp only [lof_principalSymbol]
  refine ⟨fun hij ↦ semiclassicalBracket_symbol_of_lt hd x y hij, fun hij ↦ ?_⟩
  rw [semiclassicalBracket_symbol_of_le hd x y hij]
  exact ⟨principalSymbol F (i + j - d)
    ⟨x.val * y.val - y.val * x.val, hd.commutator_mem_of_le x.property y.property hij⟩, rfl⟩

/-- Uniqueness of `semiclassicalBracket hd`: any `R`-bilinear map `B` on `AssociatedGraded F`
matching the piecewise symbol formula equals `semiclassicalBracket hd`. -/
theorem eq_semiclassicalBracket_of_symbol (hd : HasCommutatorDegree F d)
    {B : AssociatedGraded F →ₗ[R] AssociatedGraded F →ₗ[R] AssociatedGraded F}
    (hB : ∀ (i j : ℕ) (x : F i) (y : F j), B (symbol F i x) (symbol F j y) =
      if hij : i + j < d then 0
      else symbol F (i + j - d)
        ⟨x.val * y.val -
            y.val * x.val, hd.commutator_mem_of_le x.property y.property (Nat.le_of_not_lt hij)⟩) :
    B = semiclassicalBracket hd :=
  linearMap_ext_symbol fun i x ↦ linearMap_ext_symbol fun j y ↦ by
    rw [hB, semiclassicalBracket_symbol]

/-- Existence and uniqueness of the degree-`-d` graded Poisson bracket on `AssociatedGraded F`
given on symbols by the commutator formula. -/
theorem existsUnique_semiclassicalBracket (hd : HasCommutatorDegree F d) :
    ∃! B : AssociatedGraded F →ₗ[R] AssociatedGraded F →ₗ[R] AssociatedGraded F,
      @LinearMap.IsGradedPoissonBracket R _ (GradedPiece F) _ _ hd.gCommRing
          inferInstance B d ∧
        ∀ (i j : ℕ) (x : F i) (y : F j), B (symbol F i x) (symbol F j y) =
          if hij : i + j < d then 0
          else symbol F (i + j - d)
            ⟨x.val * y.val -
                y.val * x.val, hd.commutator_mem_of_le x.property y.property
                    (Nat.le_of_not_lt hij)⟩ :=
  ⟨semiclassicalBracket hd,
    ⟨isGradedPoissonBracket_semiclassicalBracket hd,
      fun _ _ x y ↦ semiclassicalBracket_symbol hd x y⟩,
    fun _ ⟨_, hB⟩ ↦ eq_semiclassicalBracket_of_symbol hd hB⟩

/-- Functoriality of the associated graded semiclassical Poisson bracket: for a filtered `R`-algebra
morphism `φ : A →ₐ[R] B` between filtered algebras of the same commutator degree `d`,
`mapAssociatedGraded hφ` is a Poisson `R`-algebra morphism. -/
theorem isPoissonAlgHom_mapAssociatedGraded
    {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    (hdA : HasCommutatorDegree FA d) (hdB : HasCommutatorDegree FB d)
    {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    @LinearMap.IsPoissonAlgHom R _ (AssociatedGraded FA) (AssociatedGraded FB)
      hdA.commRingAssociatedGraded inferInstance hdB.commRingAssociatedGraded inferInstance
      (semiclassicalBracket hdA) (semiclassicalBracket hdB) (mapAssociatedGraded hφ) := by
  let _ : IsAlmostCommutative FA := hdA.isAlmostCommutative
  let _ : IsAlmostCommutative FB := hdB.isAlmostCommutative
  rw [LinearMap.isPoissonAlgHom_iff]
  intro x y
  refine symbol_induction x (by simp) (fun i a ↦ symbol_induction y (by simp) (fun j b ↦ ?_)
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂]))
    (fun _ _ ih₁ ih₂ ↦ by simp only [map_add, LinearMap.add_apply, ih₁, ih₂])
  rw [mapAssociatedGraded_symbol, mapAssociatedGraded_symbol]
  by_cases hij : i + j < d
  · rw [semiclassicalBracket_symbol_of_lt hdA a b hij, map_zero,
      semiclassicalBracket_symbol_of_lt hdB _ _ hij]
  · have hle : d ≤ i + j := Nat.le_of_not_lt hij
    rw [semiclassicalBracket_symbol_of_le hdA a b hle, mapAssociatedGraded_symbol,
      semiclassicalBracket_symbol_of_le hdB _ _ hle]
    exact congrArg (symbol FB (i + j - d)) (Subtype.ext (by simp [map_sub, map_mul]))
end PoissonProperties
end SemiclassicalBracket
end Algebra.Filtration
