module

public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
public import TauCeti.Geometry.Toric.Analytic.Torus.Topology

/-!
# Tube Uniformization, Tropical Torus Valuations, and Siegel Tube Regions

For an integral lattice `i : N →+ V` (`TauCeti.Toric.IsIntegralLattice i`), `V × V` uniformizes
`ComplexTorus N` via `z ↦ (m ↦ exp (2πi (⟨m, z.1⟩ + i ⟨m, z.2⟩)))` with kernel `i(N) × {0}`, and
its radial part defines the tropical torus valuation `t ↦ (-log ‖t(·)‖ / (2π)) ∈ V` and Siegel
tube regions. On the Siegel tube over `y₀ + σ`, a character `m` is bounded in norm iff
`m ∈ dualSemigroup hi σ`, with sharp bound `exp (-2π ⟨m, y₀⟩)`.

## Main declarations

* `PaperLib.Toric.IsIntegralLattice.tubeExp`, `PaperLib.Toric.IsIntegralLattice.tubeExpAddChar`:
  tube exponential uniformization `V × V → ComplexTorus N`, kernel, surjectivity, and continuity.
* `PaperLib.Toric.IsIntegralLattice.torusValuation`: tropical torus valuation `ComplexTorus N → V`,
  uniqueness, norm recovery, homomorphism laws, surjectivity, kernel, and continuity.
* `PaperLib.Toric.IsIntegralLattice.siegelTube`: Siegel tube regions and the cone character
  boundedness theorem
  `PaperLib.Toric.IsIntegralLattice.mem_dualSemigroup_iff_bddAbove_siegelTube`, with rank-2
  witnesses `PaperLib.Toric.exists_ne_zero_bddAbove_siegelTube_positiveQuadrantCone`
  and `PaperLib.Toric.exists_not_bddAbove_siegelTube_positiveQuadrantCone`.

## References

* A. Ash, D. Mumford, M. Rapoport, Y.-S. Tai, *Smooth Compactifications of Locally Symmetric
  Varieties*, Cambridge University Press, 2010, DOI `10.1017/cbo9780511674693`.
* V. Guillemin, *Kaehler structures on toric varieties*, J. Differential Geom. 40 (1994), no. 2,
  285–309, DOI `10.4310/jdg/1214455538`.
* K. Kaveh, C. Manon, *Khovanskii Bases, Higher Rank Valuations, and Tropical Geometry*, SIAM J.
  Appl. Algebra Geom. 3 (2019), no. 2, 292–336, DOI `10.1137/17m1160148`.
-/

public section

namespace PaperLib.Toric

open TauCeti.Toric

/-! ### Tube exponential uniformization -/

section TubeExp

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The tube exponential map `V × V → ComplexTorus N` sending `z = (x, y)` to the character
`m ↦ exp (2πi (⟨m, x⟩ + i ⟨m, y⟩))`. -/
noncomputable def IsIntegralLattice.tubeExp (hi : IsIntegralLattice i) (z : V × V) :
    ComplexTorus N where
  toFun m := Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I *
      ((hi.realCharacter m z.1 : ℂ) + Complex.I * (hi.realCharacter m z.2 : ℂ))))
    (Complex.exp_ne_zero _)
  map_zero_eq_one' := by ext; simp
  map_add_eq_mul' m₁ m₂ := by
    ext
    simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, Units.val_mul, Units.val_mk0,
      ← Complex.exp_add]
    congr 1; ring

/-- Definitional unfolding of `IsIntegralLattice.tubeExp`. -/
theorem IsIntegralLattice.tubeExp_def (hi : IsIntegralLattice i) (z : V × V) :
    tubeExp hi z =
      { toFun := fun m ↦ Units.mk0
          (Complex.exp (2 * Real.pi * Complex.I *
            ((hi.realCharacter m z.1 : ℂ) + Complex.I * (hi.realCharacter m z.2 : ℂ))))
          (Complex.exp_ne_zero _)
        map_zero_eq_one' := by ext; simp
        map_add_eq_mul' := fun m₁ m₂ ↦ by
          ext
          simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, Units.val_mul,
            Units.val_mk0, ← Complex.exp_add]
          congr 1; ring } :=
  (rfl)

/-- Evaluating `tubeExp hi z` at `m` gives `exp (2πi (⟨m, z.1⟩ + i ⟨m, z.2⟩))` in `ℂ`. -/
@[simp, grind =]
theorem IsIntegralLattice.val_tubeExp_apply (hi : IsIntegralLattice i) (z : V × V)
    (m : IntegralCharacter N) :
    ((tubeExp hi z m : ℂˣ) : ℂ) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((hi.realCharacter m z.1 : ℂ) + Complex.I * (hi.realCharacter m z.2 : ℂ))) :=
  (rfl)

/-- The complex norm of `tubeExp hi z` at `m` equals `exp (-2π ⟨m, z.2⟩)`. -/
@[grind =]
theorem IsIntegralLattice.norm_tubeExp_apply (hi : IsIntegralLattice i) (z : V × V)
    (m : IntegralCharacter N) :
    ‖((tubeExp hi z m : ℂˣ) : ℂ)‖ = Real.exp (-2 * Real.pi * hi.realCharacter m z.2) := by
  rw [val_tubeExp_apply, Complex.norm_exp]
  congr 1; simp [mul_add, ← mul_assoc]

/-- The tube exponential map sends `0` to `1`. -/
@[simp]
theorem IsIntegralLattice.tubeExp_zero (hi : IsIntegralLattice i) : tubeExp hi 0 = 1 := by
  ext m : 2; simp

/-- The tube exponential map converts addition into multiplication in `ComplexTorus N`. -/
@[simp]
theorem IsIntegralLattice.tubeExp_add (hi : IsIntegralLattice i) (z w : V × V) :
    tubeExp hi (z + w) = tubeExp hi z * tubeExp hi w := by
  ext m : 2
  simp only [mul_apply, Units.val_mul, val_tubeExp_apply, Prod.fst_add, Prod.snd_add,
    map_add, Complex.ofReal_add, ← Complex.exp_add]
  congr 1; ring

/-- The tube exponential map bundled as an additive character `AddChar (V × V) (ComplexTorus N)`. -/
noncomputable def IsIntegralLattice.tubeExpAddChar (hi : IsIntegralLattice i) :
    AddChar (V × V) (ComplexTorus N) where
  toFun := tubeExp hi
  map_zero_eq_one' := tubeExp_zero hi
  map_add_eq_mul' := tubeExp_add hi

/-- Evaluating `tubeExpAddChar hi` at `z` yields `tubeExp hi z`. -/
@[simp]
theorem IsIntegralLattice.tubeExpAddChar_apply (hi : IsIntegralLattice i) (z : V × V) :
    tubeExpAddChar hi z = tubeExp hi z :=
  (rfl)

/-- The tube exponential map converts negation into inversion. -/
@[simp]
theorem IsIntegralLattice.tubeExp_neg (hi : IsIntegralLattice i) (z : V × V) :
    tubeExp hi (-z) = (tubeExp hi z)⁻¹ :=
  AddChar.map_neg_eq_inv (M := ComplexTorus N) (tubeExpAddChar hi) z

/-- The tube exponential map converts subtraction into division. -/
theorem IsIntegralLattice.tubeExp_sub (hi : IsIntegralLattice i) (z w : V × V) :
    tubeExp hi (z - w) = tubeExp hi z / tubeExp hi w :=
  AddChar.map_sub_eq_div (M := ComplexTorus N) (tubeExpAddChar hi) z w

/-- The tube exponential map converts natural scalar multiples into natural powers. -/
theorem IsIntegralLattice.tubeExp_nsmul (hi : IsIntegralLattice i) (k : ℕ) (z : V × V) :
    tubeExp hi (k • z) = tubeExp hi z ^ k :=
  (tubeExpAddChar hi).map_nsmul_eq_pow k z

/-- The tube exponential map converts integer scalar multiples into integer powers. -/
theorem IsIntegralLattice.tubeExp_zsmul (hi : IsIntegralLattice i) (k : ℤ) (z : V × V) :
    tubeExp hi (k • z) = tubeExp hi z ^ k :=
  AddChar.map_zsmul_eq_zpow (M := ComplexTorus N) (tubeExpAddChar hi) k z

/-- Points `(i n, 0)` of the real integral lattice lie in the kernel of `tubeExp`. -/
@[simp]
theorem IsIntegralLattice.tubeExp_lattice_zero (hi : IsIntegralLattice i) (n : N) :
    tubeExp hi (i n, 0) = 1 := by
  ext m : 2
  simp only [val_tubeExp_apply, hi.realCharacter_apply, map_zero, Complex.ofReal_intCast,
    Complex.ofReal_zero, mul_zero, add_zero, one_apply, Units.val_one, Complex.exp_eq_one_iff]
  exact ⟨m n, by ring⟩

/-- Translating the first coordinate by a lattice vector `i n` leaves `tubeExp` invariant. -/
@[simp]
theorem IsIntegralLattice.tubeExp_add_lattice_fst (hi : IsIntegralLattice i) (z : V × V) (n : N) :
    tubeExp hi (z.1 + i n, z.2) = tubeExp hi z := by
  have h : (z.1 + i n, z.2) = z + (i n, 0) := by ext <;> simp
  rw [h, tubeExp_add hi, tubeExp_lattice_zero hi, mul_one (M := ComplexTorus N)]

/-- The kernel of `tubeExp` is precisely `i(N) × {0}`. -/
theorem IsIntegralLattice.tubeExp_eq_one_iff (hi : IsIntegralLattice i) (z : V × V) :
    tubeExp hi z = 1 ↔ (∃ n : N, i n = z.1) ∧ z.2 = 0 := by
  constructor
  · intro hz
    let _ := hi.free; let _ := hi.finite
    let ι := Module.Free.ChooseBasisIndex ℤ N
    let b : Module.Basis ι ℤ N := Module.Free.chooseBasis ℤ N
    have hz2 : z.2 = 0 := by
      refine (hi.isBaseChange.basis b).ext_elem fun j ↦ ?_
      rw [map_zero]
      have hnorm : ‖((tubeExp hi z (b.coord j).toAddMonoidHom : ℂˣ) : ℂ)‖ = 1 := by simp [hz]
      rw [norm_tubeExp_apply hi, Real.exp_eq_one_iff, mul_eq_zero,
        hi.realCharacter_coord b j] at hnorm
      rcases hnorm with hpi | hcoord
      · exfalso; linarith [Real.pi_pos]
      · simpa [Module.Basis.coord_apply] using hcoord
    refine ⟨?_, hz2⟩
    have hint (j : ι) : ∃ k : ℤ, hi.realCharacter (b.coord j).toAddMonoidHom z.1 = k := by
      have hj : ((tubeExp hi z (b.coord j).toAddMonoidHom : ℂˣ) : ℂ) = 1 := by simp [hz]
      rw [val_tubeExp_apply hi, hz2, map_zero, Complex.ofReal_zero, mul_zero, add_zero,
        Complex.exp_eq_one_iff] at hj
      obtain ⟨k, hk⟩ := hj
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk' : ((hi.realCharacter (b.coord j).toAddMonoidHom z.1 : ℝ) : ℂ) = (k : ℂ) :=
        mul_left_cancel₀ h2pi (by linear_combination hk)
      exact ⟨k, by exact_mod_cast hk'⟩
    choose k hk using hint
    have _ : Finite ι := Module.Finite.finite_basis b
    let _ : Fintype ι := Fintype.ofFinite ι
    refine ⟨b.equivFun.symm k, (hi.isBaseChange.basis b).ext_elem fun j ↦ ?_⟩
    rw [← Module.Basis.coord_apply, ← hi.realCharacter_coord b j, hi.realCharacter_apply]
    have hcoord : (b.coord j).toAddMonoidHom (b.equivFun.symm k) = k j := by
      rw [LinearMap.toAddMonoidHom_coe, Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]
      exact congrFun (b.equivFun.apply_symm_apply k) j
    rw [hcoord, ← hk j, hi.realCharacter_coord b j, Module.Basis.coord_apply]
  · rintro ⟨⟨n, h1⟩, h2⟩
    have hz : z = (i n, 0) := Prod.ext h1.symm h2
    rw [hz]; exact tubeExp_lattice_zero hi n

/-- Two points `z, w ∈ V × V` have the same image under `tubeExp` iff their real parts differ by a
lattice vector in `i(N)` and their imaginary parts coincide. -/
theorem IsIntegralLattice.tubeExp_eq_tubeExp_iff (hi : IsIntegralLattice i) (z w : V × V) :
    tubeExp hi z = tubeExp hi w ↔ (∃ n : N, i n = z.1 - w.1) ∧ z.2 = w.2 := by
  rw [← div_eq_one (G := ComplexTorus N), ← tubeExp_sub hi, tubeExp_eq_one_iff hi,
    Prod.fst_sub, Prod.snd_sub, sub_eq_zero]

/-- The tube exponential map `V × V → ComplexTorus N` is surjective without any topological
assumptions on `V`. -/
theorem IsIntegralLattice.tubeExp_surjective (hi : IsIntegralLattice i) :
    Function.Surjective (tubeExp hi) := by
  intro t
  let _ := hi.free; let _ := hi.finite
  let ι := Module.Free.ChooseBasisIndex ℤ N
  let b : Module.Basis ι ℤ N := Module.Free.chooseBasis ℤ N
  let B := hi.isBaseChange.basis b
  have _ : Finite ι := Module.Finite.finite_basis b
  let _ : Fintype ι := Fintype.ofFinite ι
  let x : V := B.equivFun.symm fun j ↦
    Complex.arg ((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ) / (2 * Real.pi)
  let y : V := B.equivFun.symm fun j ↦
    -Real.log ‖((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ)‖ / (2 * Real.pi)
  refine ⟨(x, y), b.complexTorusCoordinates.injective ?_⟩
  ext j : 2
  simp only [Module.Basis.complexTorusCoordinates_apply, val_tubeExp_apply, hi.realCharacter_coord]
  have hx : B.coord j x =
      Complex.arg ((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ) / (2 * Real.pi) := by
    rw [Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]
    exact congrFun (B.equivFun.apply_symm_apply _) j
  have hy : B.coord j y =
      -Real.log ‖((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ)‖ / (2 * Real.pi) := by
    rw [Module.Basis.coord_apply, ← Module.Basis.equivFun_apply]
    exact congrFun (B.equivFun.apply_symm_apply _) j
  rw [hx, hy]
  set w : ℂ := ((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 (Units.ne_zero _)
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I *
        ((Complex.arg w / (2 * Real.pi) : ℝ) + Complex.I * (-Real.log ‖w‖ / (2 * Real.pi) : ℝ)) =
      (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    push_cast; field_simp [hpi]; ring_nf; simp [Complex.I_sq]
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hw_pos,
    Complex.norm_mul_exp_arg_mul_I]

end TubeExp

/-! ### Tropical torus valuation -/

section TorusValuation

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- Every torus point `t` determines `v ∈ V` with `⟨m, v⟩ = -log ‖t(m)‖ / (2π)` for all `m`. -/
theorem IsIntegralLattice.exists_realCharacter_eq_neg_log_norm_div_twoPi
    (hi : IsIntegralLattice i) (t : ComplexTorus N) :
    ∃ v : V, ∀ m : IntegralCharacter N,
      hi.realCharacter m v = -Real.log ‖((t m : ℂˣ) : ℂ)‖ / (2 * Real.pi) :=
  hi.exists_realCharacter_apply_eq
    { toFun := fun m ↦ -Real.log ‖((t m : ℂˣ) : ℂ)‖ / (2 * Real.pi)
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [AddChar.map_add_eq_mul, Units.val_mul, norm_mul,
          Real.log_mul (norm_ne_zero_iff.2 (t a).ne_zero) (norm_ne_zero_iff.2 (t b).ne_zero)]
        ring }

/-- The tropical valuation `ComplexTorus N → V` characterized by
`⟨m, torusValuation hi t⟩ = -log ‖t(m)‖ / (2π)`. -/
noncomputable def IsIntegralLattice.torusValuation (hi : IsIntegralLattice i)
    (t : ComplexTorus N) : V :=
  Classical.choose (exists_realCharacter_eq_neg_log_norm_div_twoPi hi t)

/-- Definitional unfolding of `IsIntegralLattice.torusValuation`. -/
theorem IsIntegralLattice.torusValuation_def (hi : IsIntegralLattice i) (t : ComplexTorus N) :
    torusValuation hi t =
      Classical.choose (exists_realCharacter_eq_neg_log_norm_div_twoPi hi t) :=
  (rfl)

/-- Pairing `torusValuation hi t` with any integral character `m` gives `-log ‖t(m)‖ / (2π)`. -/
@[simp, grind =]
theorem IsIntegralLattice.realCharacter_torusValuation (hi : IsIntegralLattice i)
    (m : IntegralCharacter N) (t : ComplexTorus N) :
    hi.realCharacter m (torusValuation hi t) = -Real.log ‖((t m : ℂˣ) : ℂ)‖ / (2 * Real.pi) :=
  Classical.choose_spec (exists_realCharacter_eq_neg_log_norm_div_twoPi hi t) m

/-- Uniqueness of `torusValuation` from its pairings with all integral characters. -/
theorem IsIntegralLattice.eq_torusValuation (hi : IsIntegralLattice i) {t : ComplexTorus N}
    {v : V} (hv : ∀ m : IntegralCharacter N,
      hi.realCharacter m v = -Real.log ‖((t m : ℂˣ) : ℂ)‖ / (2 * Real.pi)) :
    v = torusValuation hi t := by
  let _ := hi.free; let _ := hi.finite
  let b := Module.Free.chooseBasis ℤ N
  refine (hi.isBaseChange.basis b).ext_elem fun j ↦ ?_
  have h1 := hv (b.coord j).toAddMonoidHom
  have h2 := realCharacter_torusValuation hi (b.coord j).toAddMonoidHom t
  rw [hi.realCharacter_coord b j] at h1 h2
  simpa only [Module.Basis.coord_apply] using h1.trans h2.symm

/-- Every character norm is recovered via `‖t(m)‖ = exp (-2π ⟨m, torusValuation hi t⟩)`. -/
theorem IsIntegralLattice.norm_apply_eq_exp_torusValuation (hi : IsIntegralLattice i)
    (t : ComplexTorus N) (m : IntegralCharacter N) :
    ‖((t m : ℂˣ) : ℂ)‖ = Real.exp (-2 * Real.pi * hi.realCharacter m (torusValuation hi t)) := by
  rw [realCharacter_torusValuation hi]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hcalc : -2 * Real.pi * (-Real.log ‖((t m : ℂˣ) : ℂ)‖ / (2 * Real.pi)) =
      Real.log ‖((t m : ℂˣ) : ℂ)‖ := by field_simp [hpi]
  rw [hcalc, Real.exp_log (norm_pos_iff.2 (Units.ne_zero _))]

/-- The tropical valuation of `1` is `0`. -/
@[simp]
theorem IsIntegralLattice.torusValuation_one (hi : IsIntegralLattice i) :
    torusValuation hi 1 = 0 :=
  (eq_torusValuation hi fun m ↦ by simp).symm

/-- The tropical valuation converts multiplication into addition. -/
@[simp]
theorem IsIntegralLattice.torusValuation_mul (hi : IsIntegralLattice i)
    (s t : ComplexTorus N) :
    torusValuation hi (s * t) = torusValuation hi s + torusValuation hi t := by
  refine (eq_torusValuation hi fun m ↦ ?_).symm
  rw [map_add, realCharacter_torusValuation hi, realCharacter_torusValuation hi, mul_apply,
    Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 (s m).ne_zero) (norm_ne_zero_iff.2 (t m).ne_zero)]
  ring

/-- The tropical valuation converts inversion into negation. -/
@[simp]
theorem IsIntegralLattice.torusValuation_inv (hi : IsIntegralLattice i) (t : ComplexTorus N) :
    torusValuation hi t⁻¹ = -torusValuation hi t := by
  refine (eq_torusValuation hi fun m ↦ ?_).symm
  rw [map_neg, realCharacter_torusValuation hi, AddChar.inv_apply, AddChar.map_neg_eq_inv,
    Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]
  ring

/-- The tropical valuation converts natural powers into natural scalar multiples. -/
@[simp]
theorem IsIntegralLattice.torusValuation_pow (hi : IsIntegralLattice i) (t : ComplexTorus N)
    (k : ℕ) :
    torusValuation hi (t ^ k) = k • torusValuation hi t := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, torusValuation_mul hi, ih, succ_nsmul]

/-- The tropical valuation converts integer powers into integer scalar multiples. -/
@[simp]
theorem IsIntegralLattice.torusValuation_zpow (hi : IsIntegralLattice i) (t : ComplexTorus N)
    (k : ℤ) :
    torusValuation hi (t ^ k) = k • torusValuation hi t := by
  cases k with
  | ofNat k => simp
  | negSucc k => simp [zpow_negSucc, negSucc_zsmul]

/-- Composing `torusValuation` with `tubeExp` projects onto `z.2`. -/
@[simp]
theorem IsIntegralLattice.torusValuation_tubeExp (hi : IsIntegralLattice i) (z : V × V) :
    torusValuation hi (tubeExp hi z) = z.2 := by
  refine (eq_torusValuation hi fun m ↦ ?_).symm
  rw [norm_tubeExp_apply hi, Real.log_exp]
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hpi]

/-- The tropical valuation `ComplexTorus N → V` is surjective. -/
theorem IsIntegralLattice.torusValuation_surjective (hi : IsIntegralLattice i) :
    Function.Surjective (torusValuation hi) :=
  fun y ↦ ⟨tubeExp hi (0, y), torusValuation_tubeExp hi (0, y)⟩

/-- The kernel of `torusValuation` is the compact subtorus where every character has norm `1`. -/
theorem IsIntegralLattice.torusValuation_eq_zero_iff (hi : IsIntegralLattice i)
    (t : ComplexTorus N) :
    torusValuation hi t = 0 ↔ ∀ m : IntegralCharacter N, ‖((t m : ℂˣ) : ℂ)‖ = 1 := by
  constructor
  · intro ht m
    rw [norm_apply_eq_exp_torusValuation hi t m, ht, map_zero, mul_zero, Real.exp_zero]
  · intro ht
    exact (eq_torusValuation hi fun m ↦ by simp [ht m]).symm

end TorusValuation

/-! ### Siegel tube regions and cone character boundedness -/

section SiegelTube

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The Siegel tube region in `ComplexTorus N` over `S ⊆ V`, defined as `torusValuation ⁻¹' S`. -/
noncomputable def IsIntegralLattice.siegelTube (hi : IsIntegralLattice i) (S : Set V) :
    Set (ComplexTorus N) :=
  torusValuation hi ⁻¹' S

/-- Definitional unfolding of `IsIntegralLattice.siegelTube`. -/
theorem IsIntegralLattice.siegelTube_def (hi : IsIntegralLattice i) (S : Set V) :
    siegelTube hi S = torusValuation hi ⁻¹' S :=
  (rfl)

/-- A torus point `t` belongs to `siegelTube hi S` iff its tropical valuation `torusValuation hi t`
lies in `S`. -/
@[simp, grind =]
theorem IsIntegralLattice.mem_siegelTube_iff (hi : IsIntegralLattice i) {S : Set V}
    {t : ComplexTorus N} :
    t ∈ siegelTube hi S ↔ torusValuation hi t ∈ S :=
  Iff.rfl

/-- A point `tubeExp hi z` belongs to `siegelTube hi S` iff its imaginary part `z.2` lies in `S`. -/
@[grind =]
theorem IsIntegralLattice.tubeExp_mem_siegelTube_iff (hi : IsIntegralLattice i) (z : V × V)
    (S : Set V) :
    tubeExp hi z ∈ siegelTube hi S ↔ z.2 ∈ S := by
  rw [mem_siegelTube_iff, torusValuation_tubeExp]

/-- Under `tubeExp`, the Siegel tube over `S ⊆ V` is the image of `V × S`. -/
theorem IsIntegralLattice.image_tubeExp_univ_prod (hi : IsIntegralLattice i) (S : Set V) :
    tubeExp hi '' (Set.univ ×ˢ S) = siegelTube hi S := by
  ext t
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨z, ⟨_, hz⟩, rfl⟩
    exact (tubeExp_mem_siegelTube_iff hi z S).2 hz
  · obtain ⟨z, rfl⟩ := tubeExp_surjective hi t
    exact ⟨z, ⟨trivial, (tubeExp_mem_siegelTube_iff hi z S).1 ht⟩, rfl⟩

/-- Siegel tube regions are invariant under multiplication by elements of zero torus valuation. -/
theorem IsIntegralLattice.mul_mem_siegelTube_iff_of_torusValuation_eq_zero
    (hi : IsIntegralLattice i) {t₀ : ComplexTorus N} (ht₀ : torusValuation hi t₀ = 0)
    (t : ComplexTorus N) (S : Set V) :
    t₀ * t ∈ siegelTube hi S ↔ t ∈ siegelTube hi S := by
  rw [mem_siegelTube_iff, mem_siegelTube_iff, torusValuation_mul, ht₀, zero_add]

/-- Every character `m ∈ dualSemigroup hi σ` satisfies `‖t(m)‖ ≤ exp (-2π ⟨m, y₀⟩)` on the Siegel
tube over `y₀ + σ`. -/
theorem IsIntegralLattice.norm_apply_le_of_mem_siegelTube_translate (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {y₀ : V} {m : IntegralCharacter N} (hm : m ∈ dualSemigroup hi σ)
    {t : ComplexTorus N} (ht : t ∈ siegelTube hi ((y₀ + ·) '' (σ : Set V))) :
    ‖((t m : ℂˣ) : ℂ)‖ ≤ Real.exp (-2 * Real.pi * hi.realCharacter m y₀) := by
  obtain ⟨u, hu, hval⟩ := (mem_siegelTube_iff hi).1 ht
  rw [norm_apply_eq_exp_torusValuation hi, ← hval, map_add, Real.exp_le_exp]
  have hmu : 0 ≤ hi.realCharacter m u := (mem_dualSemigroup hi m).1 hm hu
  nlinarith [Real.pi_pos]

/-- Every character `m ∈ dualSemigroup hi σ` has norm at most `1` on the Siegel tube over `σ`. -/
theorem IsIntegralLattice.norm_apply_le_one_of_mem_siegelTube (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} {m : IntegralCharacter N} (hm : m ∈ dualSemigroup hi σ)
    {t : ComplexTorus N} (ht : t ∈ siegelTube hi (σ : Set V)) :
    ‖((t m : ℂˣ) : ℂ)‖ ≤ 1 := by
  have ht' : t ∈ siegelTube hi (((0 : V) + ·) '' (σ : Set V)) := by simpa using ht
  simpa using norm_apply_le_of_mem_siegelTube_translate hi hm ht'

/-- **Siegel-tube cone boundedness theorem**: for any pointed cone `σ` in `V` and shift `y₀ ∈ V`,
an integral character `m` belongs to `dualSemigroup hi σ` if and only if its complex norm is
bounded above on the Siegel tube over `y₀ + σ`. -/
theorem IsIntegralLattice.mem_dualSemigroup_iff_bddAbove_siegelTube (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) (y₀ : V) (m : IntegralCharacter N) :
    m ∈ dualSemigroup hi σ ↔
      BddAbove ((fun t : ComplexTorus N ↦ ‖((t m : ℂˣ) : ℂ)‖) ''
        siegelTube hi ((y₀ + ·) '' (σ : Set V))) := by
  constructor
  · intro hm
    refine ⟨Real.exp (-2 * Real.pi * hi.realCharacter m y₀), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact norm_apply_le_of_mem_siegelTube_translate hi hm ht
  · rintro ⟨B, hB⟩
    rw [mem_dualSemigroup]
    intro u hu
    by_contra hneg
    push Not at hneg
    have hpos : 0 < -2 * Real.pi * hi.realCharacter m u := by nlinarith [Real.pi_pos]
    have hB_pos : 0 < B := by
      have ht0 : tubeExp hi (0, y₀ + 0) ∈ siegelTube hi ((y₀ + ·) '' (σ : Set V)) :=
        (tubeExp_mem_siegelTube_iff hi (0, y₀ + 0) _).2 ⟨0, σ.zero_mem, rfl⟩
      exact lt_of_lt_of_le (norm_pos_iff.2 (Units.ne_zero _)) (hB ⟨_, ht0, rfl⟩)
    let c : ℝ := (|Real.log B - (-2 * Real.pi * hi.realCharacter m y₀)| + 1) /
      (-2 * Real.pi * hi.realCharacter m u)
    have hcu : c • u ∈ σ := Submodule.smul_mem σ ⟨c, div_nonneg (by positivity) hpos.le⟩ hu
    have ht_mem : tubeExp hi (0, y₀ + c • u) ∈ siegelTube hi ((y₀ + ·) '' (σ : Set V)) :=
      (tubeExp_mem_siegelTube_iff hi (0, y₀ + c • u) _).2 ⟨c • u, hcu, rfl⟩
    have hle : ‖((tubeExp hi (0, y₀ + c • u) m : ℂˣ) : ℂ)‖ ≤ B := hB ⟨_, ht_mem, rfl⟩
    rw [norm_tubeExp_apply hi, Prod.snd, map_add, map_smul, smul_eq_mul] at hle
    have hlog_le : -2 * Real.pi * (hi.realCharacter m y₀ + c * hi.realCharacter m u) ≤
        Real.log B := by rwa [← Real.exp_le_exp, Real.exp_log hB_pos]
    have hcalc : c * (-2 * Real.pi * hi.realCharacter m u) =
        |Real.log B - (-2 * Real.pi * hi.realCharacter m y₀)| + 1 := div_mul_cancel₀ _ hpos.ne'
    have habs := le_abs_self (Real.log B - (-2 * Real.pi * hi.realCharacter m y₀))
    linarith

end SiegelTube

/-! ### Continuity in normed ambient vector spaces -/

section Continuity

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V] {i : N →+ V}

/-- When `V` is a normed real vector space, `IsIntegralLattice.tubeExp` is continuous. -/
theorem IsIntegralLattice.continuous_tubeExp (hi : IsIntegralLattice i) :
    Continuous (tubeExp hi) := by
  have _ : FiniteDimensional ℝ V := hi.finiteDimensional
  rw [continuous_complexTorus_iff]
  intro m
  have hcont_re : Continuous (hi.realCharacter m) :=
    (hi.realCharacter m).continuous_of_finiteDimensional
  refine (Units.isOpenEmbedding_val (R := ℂ)).isEmbedding.continuous_iff.2 ?_
  have hval : (Units.val ∘ fun z : V × V ↦ tubeExp hi z m) = fun z : V × V ↦
      Complex.exp (2 * Real.pi * Complex.I *
        ((hi.realCharacter m z.1 : ℂ) + Complex.I * (hi.realCharacter m z.2 : ℂ))) :=
    funext fun z ↦ val_tubeExp_apply hi z m
  rw [hval]; fun_prop

/-- When `V` is a normed real vector space, `IsIntegralLattice.torusValuation` is continuous. -/
theorem IsIntegralLattice.continuous_torusValuation (hi : IsIntegralLattice i) :
    Continuous (torusValuation hi) := by
  let _ := hi.free; let _ := hi.finite
  let ι := Module.Free.ChooseBasisIndex ℤ N
  let b : Module.Basis ι ℤ N := Module.Free.chooseBasis ℤ N
  let B := hi.isBaseChange.basis b
  have _ : Finite ι := Module.Finite.finite_basis b
  have hfn : (torusValuation hi : ComplexTorus N → V) =
      (B.equivFun.symm : (ι → ℝ) →ₗ[ℝ] V) ∘
        fun t j ↦ -Real.log ‖((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ)‖ / (2 * Real.pi) := by
    ext t; refine B.equivFun.injective (funext fun j ↦ ?_)
    simp only [Function.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Module.Basis.equivFun_apply]
    rw [← Module.Basis.coord_apply, ← hi.realCharacter_coord b j,
      realCharacter_torusValuation hi]
  rw [hfn]
  have _ : FiniteDimensional ℝ V := hi.finiteDimensional
  refine (B.equivFun.symm.toLinearMap.continuous_of_finiteDimensional).comp
    (continuous_pi fun j ↦ ?_)
  have hnorm : Continuous fun t : ComplexTorus N ↦ ‖((t (b.coord j).toAddMonoidHom : ℂˣ) : ℂ)‖ :=
    continuous_norm.comp (Units.continuous_val.comp (continuous_complexTorus_apply _))
  exact (hnorm.log fun t ↦ norm_ne_zero_iff.2 (Units.ne_zero _)).neg.div_const (2 * Real.pi)

/-- When `V` is a normed real vector space and `S ⊆ V` is open, `siegelTube hi S` is open. -/
theorem IsIntegralLattice.isOpen_siegelTube (hi : IsIntegralLattice i) {S : Set V}
    (hS : IsOpen S) :
    IsOpen (siegelTube hi S) :=
  hS.preimage (continuous_torusValuation hi)

end Continuity

/-! ### Standard rank-2 positive quadrant cone witnesses -/

section Witnesses

/-- The positive quadrant cone in `Fin 2 → ℝ`, generated by the images of the standard basis of
`Fin 2 → ℤ` under `isIntegralLattice_intCast 2`. -/
noncomputable def positiveQuadrantCone : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ (((Int.castAddHom ℝ).compLeft (Fin 2)) '' Set.range (Pi.basisFun ℤ (Fin 2)))

/-- Definitional unfolding of `positiveQuadrantCone`. -/
theorem positiveQuadrantCone_def :
    positiveQuadrantCone = PointedCone.hull ℝ (((Int.castAddHom ℝ).compLeft (Fin 2)) ''
      Set.range (Pi.basisFun ℤ (Fin 2))) :=
  (rfl)

/-- A vector `x : Fin 2 → ℝ` belongs to `positiveQuadrantCone` iff both coordinates `x 0` and
`x 1` are nonnegative. -/
@[simp, grind =]
theorem mem_positiveQuadrantCone_iff (x : Fin 2 → ℝ) :
    x ∈ positiveQuadrantCone ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  constructor
  · intro hx
    have hdual (j : Fin 2) : (Pi.basisFun ℝ (Fin 2)).coord j ∈
        PointedCone.dual (Module.Dual.eval ℝ (Fin 2 → ℝ)) positiveQuadrantCone := by
      rw [positiveQuadrantCone_def, PointedCone.dual_hull, PointedCone.mem_dual]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; fin_cases j <;> fin_cases k <;> simp [Pi.basisFun_apply]
    exact ⟨by simpa [Pi.basisFun_apply] using hdual 0 hx,
      by simpa [Pi.basisFun_apply] using hdual 1 hx⟩
  · rintro ⟨hx0, hx1⟩
    have hgen (j : Fin 2) : Pi.basisFun ℝ (Fin 2) j ∈ positiveQuadrantCone := by
      rw [positiveQuadrantCone_def]
      refine PointedCone.subset_hull ⟨Pi.basisFun ℤ (Fin 2) j, ⟨j, rfl⟩, ?_⟩
      ext k; fin_cases j <;> fin_cases k <;> simp [Pi.basisFun_apply]
    have hsum : x = x 0 • Pi.basisFun ℝ (Fin 2) 0 + x 1 • Pi.basisFun ℝ (Fin 2) 1 := by
      ext k; fin_cases k <;> simp [Pi.basisFun_apply]
    rw [hsum]
    exact add_mem (Submodule.smul_mem _ ⟨x 0, hx0⟩ (hgen 0))
      (Submodule.smul_mem _ ⟨x 1, hx1⟩ (hgen 1))

/-- The first coordinate integral character `(n₀, n₁) ↦ n₀` on `Fin 2 → ℤ`. -/
def stdFstCharacter : IntegralCharacter (Fin 2 → ℤ) where
  toFun n := n 0
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `stdFstCharacter`. -/
theorem stdFstCharacter_def :
    stdFstCharacter = { toFun := fun n ↦ n 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :=
  (rfl)

/-- Evaluating `stdFstCharacter` at `n : Fin 2 → ℤ` returns its first coordinate `n 0`. -/
@[simp, grind =]
theorem stdFstCharacter_apply (n : Fin 2 → ℤ) : stdFstCharacter n = n 0 :=
  (rfl)

/-- The first coordinate character `stdFstCharacter` on `Fin 2 → ℤ` is nonzero. -/
theorem stdFstCharacter_ne_zero : stdFstCharacter ≠ 0 := by
  intro h
  have h1 : stdFstCharacter (Pi.single 0 1) = 0 := by simp [h]
  simp at h1

/-- Non-vacuity witness on `isIntegralLattice_intCast 2`: there exists a nonzero character whose
norm is bounded above on the Siegel tube of the positive quadrant cone. -/
theorem exists_ne_zero_bddAbove_siegelTube_positiveQuadrantCone :
    ∃ m : IntegralCharacter (Fin 2 → ℤ), m ≠ 0 ∧
      BddAbove ((fun t : ComplexTorus (Fin 2 → ℤ) ↦ ‖((t m : ℂˣ) : ℂ)‖) ''
        IsIntegralLattice.siegelTube (isIntegralLattice_intCast 2)
          (positiveQuadrantCone : Set (Fin 2 → ℝ))) := by
  refine ⟨stdFstCharacter, stdFstCharacter_ne_zero, ?_⟩
  have hm : stdFstCharacter ∈ dualSemigroup (isIntegralLattice_intCast 2) positiveQuadrantCone := by
    rw [positiveQuadrantCone_def, mem_dualSemigroup_hull_image]
    rintro _ ⟨j, rfl⟩; fin_cases j <;> simp [Pi.basisFun_apply]
  have hset : (((0 : Fin 2 → ℝ) + ·) '' (positiveQuadrantCone : Set (Fin 2 → ℝ))) =
      (positiveQuadrantCone : Set (Fin 2 → ℝ)) := by simp
  rw [← hset, ← IsIntegralLattice.mem_dualSemigroup_iff_bddAbove_siegelTube
    (isIntegralLattice_intCast 2)]
  exact hm

/-- Non-tautology witness on `isIntegralLattice_intCast 2`: there exists a character whose norm is
not bounded above on the Siegel tube of the positive quadrant cone. -/
theorem exists_not_bddAbove_siegelTube_positiveQuadrantCone :
    ∃ m : IntegralCharacter (Fin 2 → ℤ),
      ¬ BddAbove ((fun t : ComplexTorus (Fin 2 → ℤ) ↦ ‖((t m : ℂˣ) : ℂ)‖) ''
        IsIntegralLattice.siegelTube (isIntegralLattice_intCast 2)
          (positiveQuadrantCone : Set (Fin 2 → ℝ))) := by
  refine ⟨-stdFstCharacter, ?_⟩
  have hm :
      -stdFstCharacter ∉ dualSemigroup (isIntegralLattice_intCast 2) positiveQuadrantCone := by
    rw [positiveQuadrantCone_def, mem_dualSemigroup_hull_image]
    push Not
    exact ⟨Pi.basisFun ℤ (Fin 2) 0, ⟨0, rfl⟩, by simp [Pi.basisFun_apply]⟩
  have hset : (((0 : Fin 2 → ℝ) + ·) '' (positiveQuadrantCone : Set (Fin 2 → ℝ))) =
      (positiveQuadrantCone : Set (Fin 2 → ℝ)) := by simp
  rw [← hset, ← IsIntegralLattice.mem_dualSemigroup_iff_bddAbove_siegelTube
    (isIntegralLattice_intCast 2)]
  exact hm

end Witnesses

end PaperLib.Toric
