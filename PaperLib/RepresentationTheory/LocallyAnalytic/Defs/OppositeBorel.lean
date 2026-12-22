module

public import Mathlib.Algebra.Lie.OfAssociative
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat

/-!
# Opposite Borel Subgroups, Levi Decomposition, and Weyl Conjugation on `GL₂`

This module constructs opposite (lower-triangular) Borel subgroups, unipotent radical subgroups,
Levi projections, Weyl conjugation isomorphisms on `GL (Fin 2) K`, and the upper Borel Lie
subalgebra inside `M₂(E)`:

1. **Opposite Borel subgroup and Levi decomposition**: building on Layer 2's `TauCeti.GL2Borel K`
   and `TauCeti.GL2WeylElement K`, we construct `Matrix.GeneralLinearGroup.oppBorel K`,
   `Matrix.GeneralLinearGroup.oppBorelMk`, `Matrix.GeneralLinearGroup.oppBorelDiag`,
   `Matrix.GeneralLinearGroup.oppBorelTorusHom`, `Matrix.GeneralLinearGroup.oppUnipotentHom`,
   `Matrix.GeneralLinearGroup.oppUnipotentSubgroup K`,
   `Matrix.GeneralLinearGroup.upperUnipotentSubgroup K`, and the Levi decomposition
   `Matrix.GeneralLinearGroup.eq_oppBorelTorusHom_mul_oppUnipotentHom`.
2. **Weyl conjugation and upper Borel Lie subalgebra**: constructs the Weyl conjugation group
   isomorphism `Matrix.GeneralLinearGroup.oppBorelWeylEquiv : oppBorel K ≃* TauCeti.GL2Borel K`,
   proves it intertwines the diagonal projections via `Prod.swap`, and defines the upper Borel Lie
   subalgebra `Matrix.upperBorelLieSubalgebra E`.

## Main declarations

* `Matrix.GeneralLinearGroup.oppBorel`, `Matrix.GeneralLinearGroup.oppBorelMk`,
  `Matrix.GeneralLinearGroup.oppBorelDiag`, `Matrix.GeneralLinearGroup.oppBorelTorusHom`,
  `Matrix.GeneralLinearGroup.oppUnipotentHom`, `Matrix.GeneralLinearGroup.oppUnipotentSubgroup`,
  `Matrix.GeneralLinearGroup.upperUnipotentSubgroup`,
  `Matrix.GeneralLinearGroup.oppBorelWeylEquiv`, `Matrix.upperBorelLieSubalgebra`.

## References

* Pavel S. Gevorgyan, A. A. Nazaryan, *On Orbits and Bi-invariant Subsets of Binary $G$-Spaces*,
  arXiv:2307.07236 (2023) (source licensed under CC BY 4.0).
-/

public section

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Opposite Borel subgroup, Levi decomposition, and Weyl conjugation on `GL₂` -/

namespace Matrix.GeneralLinearGroup

section OppBorel

variable (K : Type*) [CommRing K]

/-- The opposite (lower-triangular) Borel subgroup `B̄(K) = {g ∈ GL₂(K) | g 0 1 = 0}`. -/
def oppBorel : Subgroup (GL (Fin 2) K) where
  carrier := {g : GL (Fin 2) K | g 0 1 = 0}
  one_mem' := rfl
  mul_mem' {g h} hg hh := by
    have hg' : g.val 0 1 = 0 := hg; have hh' : h.val 0 1 = 0 := hh
    change (g.val * h.val) 0 1 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hg', hh']
  inv_mem' {g} hg := by
    change g⁻¹.val 0 1 = 0
    have hg' : g.val 0 1 = 0 := hg
    have h00 : (g.val * g⁻¹.val) 0 0 = 1 := congrFun (congrFun g.mul_inv 0) 0
    have h01 : (g.val * g⁻¹.val) 0 1 = 0 := congrFun (congrFun g.mul_inv 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg', zero_mul, add_zero] at h00 h01
    rw [← one_mul (g⁻¹.val 0 1), ← h00, mul_comm (g.val 0 0), mul_assoc, h01, mul_zero]

theorem oppBorel_def : (oppBorel K : Set (GL (Fin 2) K)) = {g : GL (Fin 2) K | g 0 1 = 0} := (rfl)

variable {K}

@[simp, grind =]
theorem mem_oppBorel_iff {g : GL (Fin 2) K} : g ∈ oppBorel K ↔ g 0 1 = 0 := Iff.rfl

@[simp]
theorem oppBorel_apply_zero_one (b : oppBorel K) : (b : GL (Fin 2) K) 0 1 = 0 := b.property

/-- The invertible lower-triangular matrix in `GL (Fin 2) K` with diagonal units `a`, `d` and
lower-left entry `c`. -/
def oppBorelMk (a d : Kˣ) (c : K) : GL (Fin 2) K where
  val := Matrix.of ![![(a : K), 0], ![c, (d : K)]]
  inv := Matrix.of
    ![![((a⁻¹ : Kˣ) : K), 0], ![-(((d⁻¹ : Kˣ) : K) * c * ((a⁻¹ : Kˣ) : K)), ((d⁻¹ : Kˣ) : K)]]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]

@[simp, grind =]
theorem coe_oppBorelMk (a d : Kˣ) (c : K) :
    ((oppBorelMk a d c : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
      Matrix.of ![![(a : K), 0], ![c, (d : K)]] := (rfl)

/-- Every lower-triangular matrix `oppBorelMk a d c` belongs to the opposite Borel subgroup
`oppBorel K`. -/
theorem oppBorelMk_mem (a d : Kˣ) (c : K) : oppBorelMk a d c ∈ oppBorel K := by
  rw [mem_oppBorel_iff]; rfl

private theorem oppBorel_mul_diag {b c : GL (Fin 2) K} (hb : b ∈ oppBorel K) (hc : c ∈ oppBorel K)
    (i : Fin 2) : (b.val * c.val) i i = b.val i i * c.val i i := by
  have hb' : b.val 0 1 = 0 := hb; have hc' : c.val 0 1 = 0 := hc
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hb', hc']

private def oppBorelDiagCoord (i : Fin 2) : oppBorel K →* Kˣ where
  toFun b := ⟨b.val.val i i, b.val⁻¹.val i i,
    (oppBorel_mul_diag b.property ((oppBorel K).inv_mem b.property) i).symm.trans
      ((congrFun (congrFun b.val.mul_inv i) i).trans (Matrix.one_apply_eq i)),
    (oppBorel_mul_diag ((oppBorel K).inv_mem b.property) b.property i).symm.trans
      ((congrFun (congrFun b.val.inv_mul i) i).trans (Matrix.one_apply_eq i))⟩
  map_one' := Units.ext (Matrix.one_apply_eq i)
  map_mul' b c := Units.ext (oppBorel_mul_diag b.property c.property i)

/-- The opposite Borel Levi projection `π_{B̄} : B̄(K) →* Kˣ × Kˣ` extracting `(b 0 0, b 1 1)`. -/
def oppBorelDiag : oppBorel K →* Kˣ × Kˣ := (oppBorelDiagCoord 0).prod (oppBorelDiagCoord 1)

theorem oppBorelDiag_def (b : oppBorel K) :
    (((oppBorelDiag b).1 : Kˣ) : K) = (b : GL (Fin 2) K) 0 0 ∧
      (((oppBorelDiag b).2 : Kˣ) : K) = (b : GL (Fin 2) K) 1 1 := ⟨rfl, rfl⟩

@[simp, grind =]
theorem oppBorelDiag_fst_val (b : oppBorel K) :
    (((oppBorelDiag b).1 : Kˣ) : K) = (b : GL (Fin 2) K) 0 0 := (rfl)

@[simp, grind =]
theorem oppBorelDiag_snd_val (b : oppBorel K) :
    (((oppBorelDiag b).2 : Kˣ) : K) = (b : GL (Fin 2) K) 1 1 := (rfl)

@[simp, grind =]
theorem oppBorelDiag_inv_fst_val (b : oppBorel K) :
    ((((oppBorelDiag b).1)⁻¹ : Kˣ) : K) =
      ((b.val⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0 0 := (rfl)

@[simp, grind =]
theorem oppBorelDiag_inv_snd_val (b : oppBorel K) :
    ((((oppBorelDiag b).2)⁻¹ : Kˣ) : K) =
      ((b.val⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 1 := (rfl)

@[simp, grind =]
theorem oppBorelDiag_mk (a d : Kˣ) (c : K) :
    oppBorelDiag ⟨oppBorelMk a d c, oppBorelMk_mem a d c⟩ = (a, d) := by ext <;> rfl

/-- The diagonal torus embedding `Kˣ × Kˣ →* B̄(K)` sending `(a, d)` to `diag(a, d)`. -/
def oppBorelTorusHom : Kˣ × Kˣ →* oppBorel K where
  toFun p := ⟨oppBorelMk p.1 p.2 0, oppBorelMk_mem p.1 p.2 0⟩
  map_one' := Subtype.ext (ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  map_mul' p q := Subtype.ext (ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

theorem oppBorelTorusHom_def (p : Kˣ × Kˣ) :
    oppBorelTorusHom p = ⟨oppBorelMk p.1 p.2 0, oppBorelMk_mem p.1 p.2 0⟩ := (rfl)

@[simp, grind =]
theorem coe_oppBorelTorusHom (p : Kˣ × Kˣ) :
    ((oppBorelTorusHom p : oppBorel K) : GL (Fin 2) K) = oppBorelMk p.1 p.2 0 := (rfl)

/-- `oppBorelTorusHom` is a group-homomorphic section of `oppBorelDiag`. -/
@[simp, grind =]
theorem oppBorelDiag_oppBorelTorusHom (p : Kˣ × Kˣ) : oppBorelDiag (oppBorelTorusHom p) = p := by
  ext <;> rfl

/-- The opposite Borel Levi projection `oppBorelDiag` is surjective. -/
theorem oppBorelDiag_surjective : Function.Surjective (oppBorelDiag (K := K)) :=
  fun p ↦ ⟨oppBorelTorusHom p, oppBorelDiag_oppBorelTorusHom p⟩

/-- The lower unipotent additive character `K → B̄(K)` sending `c` to `oppBorelMk 1 1 c`. -/
def oppUnipotentHom : AddChar K (oppBorel K) where
  toFun c := ⟨oppBorelMk 1 1 c, oppBorelMk_mem 1 1 c⟩
  map_zero_eq_one' := Subtype.ext (ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
  map_add_eq_mul' c₁ c₂ := Subtype.ext (ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm])

theorem oppUnipotentHom_def (c : K) :
    oppUnipotentHom c = ⟨oppBorelMk 1 1 c, oppBorelMk_mem 1 1 c⟩ := (rfl)

@[simp, grind =]
theorem coe_oppUnipotentHom (c : K) :
    ((oppUnipotentHom c : oppBorel K) : GL (Fin 2) K) = oppBorelMk 1 1 c := (rfl)

@[simp, grind =]
theorem oppBorelDiag_oppUnipotentHom (c : K) : oppBorelDiag (oppUnipotentHom c) = 1 := by
  ext <;> rfl

variable (K)

/-- The lower unipotent radical subgroup `N̄(K) ≤ GL₂(K)` (image of `oppUnipotentHom`). -/
def oppUnipotentSubgroup : Subgroup (GL (Fin 2) K) :=
  ((oppBorel K).subtype.comp (oppUnipotentHom (K := K)).toMonoidHom).range

theorem oppUnipotentSubgroup_def :
    oppUnipotentSubgroup K =
      ((oppBorel K).subtype.comp (oppUnipotentHom (K := K)).toMonoidHom).range := (rfl)

/-- The upper unipotent radical subgroup `N(K) ≤ GL₂(K)` (image of `upperRightHom`). -/
def upperUnipotentSubgroup : Subgroup (GL (Fin 2) K) :=
  (upperRightHom (R := K)).toMonoidHom.range

theorem upperUnipotentSubgroup_def :
    upperUnipotentSubgroup K = (upperRightHom (R := K)).toMonoidHom.range := (rfl)

variable {K}

@[simp, grind =]
theorem mem_oppUnipotentSubgroup_iff {g : GL (Fin 2) K} :
    g ∈ oppUnipotentSubgroup K ↔ ∃ c : K, oppBorelMk 1 1 c = g := by
  rw [oppUnipotentSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩, fun ⟨c, hc⟩ ↦ ⟨Multiplicative.ofAdd c, hc⟩⟩

@[simp, grind =]
theorem mem_upperUnipotentSubgroup_iff {g : GL (Fin 2) K} :
    g ∈ upperUnipotentSubgroup K ↔ ∃ x : K, upperRightHom x = g := by
  rw [upperUnipotentSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Multiplicative.toAdd x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨Multiplicative.ofAdd x, hx⟩⟩

/-- The lower unipotent radical subgroup `oppUnipotentSubgroup K` is contained in the opposite
Borel subgroup `oppBorel K`. -/
theorem oppUnipotentSubgroup_le_oppBorel : oppUnipotentSubgroup K ≤ oppBorel K := by
  intro g hg; obtain ⟨c, rfl⟩ := mem_oppUnipotentSubgroup_iff.mp hg; exact oppBorelMk_mem 1 1 c

/-- The upper unipotent radical subgroup `upperUnipotentSubgroup K` is contained in the upper
Borel subgroup `TauCeti.GL2Borel K`. -/
theorem upperUnipotentSubgroup_le_gl2Borel : upperUnipotentSubgroup K ≤ TauCeti.GL2Borel K := by
  intro g hg; obtain ⟨x, rfl⟩ := mem_upperUnipotentSubgroup_iff.mp hg
  exact TauCeti.GL2Borel.upperRightHom_mem K x

/-- The kernel of `oppBorelDiag` is the lower unipotent radical `im(oppUnipotentHom)`. -/
theorem mem_ker_oppBorelDiag_iff {b : oppBorel K} :
    b ∈ (oppBorelDiag (K := K)).ker ↔ ∃ c : K, b = oppUnipotentHom c := by
  refine ⟨fun hb ↦ ⟨(b : GL (Fin 2) K) 1 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h0 : (b : GL (Fin 2) K) 0 0 = 1 := by
      simpa using congrArg (fun p : Kˣ × Kˣ ↦ ((p.1 : Kˣ) : K)) (MonoidHom.mem_ker.mp hb)
    have h1 : (b : GL (Fin 2) K) 1 1 = 1 := by
      simpa using congrArg (fun p : Kˣ × Kˣ ↦ ((p.2 : Kˣ) : K)) (MonoidHom.mem_ker.mp hb)
    exact Subtype.ext (ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [h0, h1, oppBorel_apply_zero_one b])
  · exact hc ▸ MonoidHom.mem_ker.mpr (oppBorelDiag_oppUnipotentHom c)

/-- Opposite Borel Levi decomposition `B̄(K) = T(K) N̄(K)`. -/
theorem eq_oppBorelTorusHom_mul_oppUnipotentHom (b : oppBorel K) :
    b = oppBorelTorusHom (oppBorelDiag b) *
      oppUnipotentHom ((((oppBorelDiag b).2⁻¹ : Kˣ) : K) * (b : GL (Fin 2) K) 1 0) := by
  refine Subtype.ext (ext fun i j ↦ ?_)
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, oppBorel_apply_zero_one b]
  · simp only [Fin.mk_zero, Fin.mk_one, Subgroup.coe_mul, Units.val_mul, coe_oppBorelTorusHom,
      coe_oppUnipotentHom, coe_oppBorelMk, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_one, mul_one,
      zero_add]
    exact (Units.mul_inv_cancel_left (oppBorelDiag b).2 ((b : GL (Fin 2) K) 1 0)).symm
  · simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem weyl_conj_apply (g : GL (Fin 2) K) (i j : Fin 2) :
    ((TauCeti.GL2WeylElement K * g * TauCeti.GL2WeylElement K : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) i j = g.val (1 - i) (1 - j) := by
  rw [Units.val_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private theorem weyl_conj_involutive (g : GL (Fin 2) K) :
    TauCeti.GL2WeylElement K * (TauCeti.GL2WeylElement K * g * TauCeti.GL2WeylElement K) *
      TauCeti.GL2WeylElement K = g := by
  have hw := TauCeti.gl2WeylElement_mul_self K
  calc TauCeti.GL2WeylElement K * (TauCeti.GL2WeylElement K * g * TauCeti.GL2WeylElement K) *
        TauCeti.GL2WeylElement K
      = (TauCeti.GL2WeylElement K * TauCeti.GL2WeylElement K) * g *
          (TauCeti.GL2WeylElement K * TauCeti.GL2WeylElement K) := by group
    _ = g := by rw [hw, one_mul, mul_one]

/-- Group isomorphism `B̄(K) ≃* B(K)` given by Weyl conjugation `b ↦ w₀ b w₀`. -/
def oppBorelWeylEquiv : oppBorel K ≃* TauCeti.GL2Borel K where
  toFun b := ⟨TauCeti.GL2WeylElement K * b.val * TauCeti.GL2WeylElement K, by
    rw [TauCeti.GL2Borel.mem_iff, weyl_conj_apply]; exact b.property⟩
  invFun b := ⟨TauCeti.GL2WeylElement K * b.val * TauCeti.GL2WeylElement K,
    mem_oppBorel_iff.mpr ((weyl_conj_apply b.val 0 1).trans (TauCeti.GL2Borel.apply_one_zero b))⟩
  left_inv b := Subtype.ext (weyl_conj_involutive b.val)
  right_inv b := Subtype.ext (weyl_conj_involutive b.val)
  map_mul' b c := Subtype.ext <| by
    calc TauCeti.GL2WeylElement K * (b.val * c.val) * TauCeti.GL2WeylElement K
        = TauCeti.GL2WeylElement K * b.val * (TauCeti.GL2WeylElement K * TauCeti.GL2WeylElement K) *
            c.val * TauCeti.GL2WeylElement K := by
          rw [TauCeti.gl2WeylElement_mul_self, mul_one]; group
      _ = (TauCeti.GL2WeylElement K * b.val * TauCeti.GL2WeylElement K) *
            (TauCeti.GL2WeylElement K * c.val * TauCeti.GL2WeylElement K) := by group

@[simp, grind =]
theorem oppBorelWeylEquiv_apply (b : oppBorel K) :
    ((oppBorelWeylEquiv b : TauCeti.GL2Borel K) : GL (Fin 2) K) =
      TauCeti.GL2WeylElement K * b.val * TauCeti.GL2WeylElement K := (rfl)

@[simp, grind =]
theorem oppBorelWeylEquiv_symm_apply (b : TauCeti.GL2Borel K) :
    ((oppBorelWeylEquiv.symm b : oppBorel K) : GL (Fin 2) K) =
      TauCeti.GL2WeylElement K * b.val * TauCeti.GL2WeylElement K := (rfl)

/-- Weyl conjugation intertwines `oppBorelDiag` and `TauCeti.GL2Borel.diag` via `Prod.swap`. -/
@[simp, grind =]
theorem gl2Borel_diag_oppBorelWeylEquiv (b : oppBorel K) :
    TauCeti.GL2Borel.diag (oppBorelWeylEquiv b) = (oppBorelDiag b).swap := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · rw [TauCeti.GL2Borel.diag_fst_val, oppBorelWeylEquiv_apply, weyl_conj_apply, Prod.fst_swap,
      oppBorelDiag_snd_val]; rfl
  · rw [TauCeti.GL2Borel.diag_snd_val, oppBorelWeylEquiv_apply, weyl_conj_apply, Prod.snd_swap,
      oppBorelDiag_fst_val]; rfl

end OppBorel

end Matrix.GeneralLinearGroup

namespace Matrix

/-- The upper Borel `E`-Lie subalgebra `𝔟(E) = {X ∈ M₂(E) | X 1 0 = 0}` inside `M₂(E)`. -/
def upperBorelLieSubalgebra (E : Type*) [CommRing E] :
    LieSubalgebra E (Matrix (Fin 2) (Fin 2) E) where
  carrier := {X : Matrix (Fin 2) (Fin 2) E | X 1 0 = 0}
  add_mem' {X Y} hX hY := by change X 1 0 + Y 1 0 = 0; rw [hX, hY, add_zero]
  zero_mem' := rfl
  smul_mem' c {X} hX := by change c • X 1 0 = 0; rw [hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    have hX' : X 1 0 = 0 := hX; have hY' : Y 1 0 = 0 := hY
    change (X * Y - Y * X) 1 0 = 0; simp [Matrix.mul_apply, Fin.sum_univ_two, hX', hY']

theorem upperBorelLieSubalgebra_def (E : Type*) [CommRing E] :
    (upperBorelLieSubalgebra E : Set (Matrix (Fin 2) (Fin 2) E)) =
      {X : Matrix (Fin 2) (Fin 2) E | X 1 0 = 0} := (rfl)

@[simp, grind =]
theorem mem_upperBorelLieSubalgebra_iff {E : Type*} [CommRing E] {X : Matrix (Fin 2) (Fin 2) E} :
    X ∈ upperBorelLieSubalgebra E ↔ X 1 0 = 0 := Iff.rfl

end Matrix
