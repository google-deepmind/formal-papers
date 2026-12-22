module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Defs.Induced

import PaperLib.Algebra.Semiring.AsymptoticSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Strassen Preordered Commutative Semirings and Asymptotic Spectral Duality

Given a commutative semiring `S` equipped with a preorder `≤`, a *Strassen preorder*
(`PaperLib.IsStrassenPreorder`) is a preorder compatible with addition and multiplication whose
natural-number embedding `(· : ℕ → S)` reflects and preserves order and makes every nonzero element
an order unit up to positive natural multiples.

Under standard Lean axioms, this module develops the asymptotic spectrum `PaperLib.SpectralPoint S`
of monotone semiring homomorphisms `S → ℝ_{\ge 0}` and proves Strassen's Asymptotic Spectral Duality
Theorem:

1. **Compactness and nonemptiness** (`PaperLib.StrassenPreorder.compactSpace_spectralPoint`,
   `PaperLib.StrassenPreorder.nonempty_spectralPoint`): `SpectralPoint S` is a nonempty compact
   topological space in the topology of pointwise convergence.
2. **Asymptotic restriction duality** (`PaperLib.StrassenPreorder.asymptoticLe_iff_forall_le`):
   for all `a, b : S`, asymptotic restriction `AsymptoticLe a b` holds if and only if `φ a ≤ φ b`
   for every `φ : SpectralPoint S`.
3. **Asymptotic rank duality and attainment**
   (`PaperLib.StrassenPreorder.isGreatest_spectralPoint_eval`,
   `PaperLib.StrassenPreorder.asymptoticRank_eq_iSup`): whenever `a = 0 ∨ (1 : S) ≤ a`, the Fekete
   limit `asymptoticRank a` of `abstractRank (a ^ n) ^ (1 / n)` is the attained maximum of `φ a`
   over `φ : SpectralPoint S`.

## Main definitions

- `PaperLib.IsStrassenPreorder`: Strassen preorder typeclass on a preordered commutative semiring.
- `PaperLib.SpectralPoint`: monotone semiring homomorphisms `S → ℝ` with nonnegative values.
- `PaperLib.StrassenPreorder.abstractRank`: minimal `r : ℕ` with `a ≤ (r : S)`.
- `PaperLib.StrassenPreorder.asymptoticRank`: Fekete limit `lim_{n → ∞} abstractRank (a ^ n)^(1/n)`.
- `PaperLib.StrassenPreorder.AsymptoticLe`: subexponential asymptotic restriction `a ≲ b`.

## Main results

- `PaperLib.StrassenPreorder.zero_le`: `0 ≤ x` holds automatically for every `x : S`.
- `PaperLib.StrassenPreorder.catalyst_cancel`: multiplicative catalyst cancellation
  `1 ≤ z → z * x ≤ z * y → x ^ L ≤ z * y ^ L`.
- `PaperLib.StrassenPreorder.tendsto_asymptoticRank`: Fekete convergence of `n`-th roots of
  `abstractRank (a ^ n)` to `asymptoticRank a`.
- `PaperLib.StrassenPreorder.compactSpace_spectralPoint`,
  `PaperLib.StrassenPreorder.nonempty_spectralPoint`: compactness and nonemptiness of the spectrum.
- `PaperLib.StrassenPreorder.asymptoticLe_iff_forall_le`: Strassen's asymptotic restriction duality.
- `PaperLib.StrassenPreorder.isGreatest_spectralPoint_eval`,
  `PaperLib.StrassenPreorder.asymptoticRank_eq_iSup`: Strassen's asymptotic rank duality.

## References

* V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152.
  doi:10.1515/crll.1988.384.102
* A. Wigderson and J. Zuiddam, *Asymptotic spectra: Theory, applications, and extensions*, survey
  monograph, 2026.
-/

public section

universe u

namespace PaperLib

/-- A preorder on a commutative semiring `S` is a *Strassen preorder* if the natural-number map
`ℕ → S` embeds order-isomorphically, addition and multiplication are monotone, and every nonzero
element absorbs every element up to a positive natural multiple. -/
class IsStrassenPreorder (S : Type u) [CommSemiring S] [Preorder S] : Prop where
  /-- Natural-number multiples of `1` reflect and preserve the order on `ℕ`. -/
  natCast_le_natCast_iff : ∀ r s : ℕ, (r : S) ≤ (s : S) ↔ r ≤ s
  /-- Addition on the right preserves the preorder. -/
  add_le_add_right : ∀ a b : S, a ≤ b → ∀ c : S, a + c ≤ b + c
  /-- Multiplication on the right preserves the preorder. -/
  mul_le_mul_right : ∀ a b : S, a ≤ b → ∀ c : S, a * c ≤ b * c
  /-- Every nonzero element `b` bounds any element `a` up to a positive natural multiple. -/
  exists_le_natCast_mul : ∀ {a b : S}, b ≠ 0 → ∃ r : ℕ, 1 ≤ r ∧ a ≤ (r : S) * b

/-- An element of the *asymptotic spectrum* of a preordered commutative semiring `S`: a monotone
map `S → ℝ` taking nonnegative values and preserving `0`, `1`, `+`, and `*`. -/
@[ext]
structure SpectralPoint (S : Type u) [CommSemiring S] [Preorder S] where
  /-- Underlying evaluation function `S → ℝ`. -/
  toFun : S → ℝ
  /-- Spectral evaluations are nonnegative. -/
  nonneg' : ∀ a, 0 ≤ toFun a
  /-- Normalization at `0`. -/
  map_zero' : toFun 0 = 0
  /-- Normalization at `1`. -/
  map_one' : toFun 1 = 1
  /-- Additivity across semiring addition. -/
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  /-- Multiplicativity across semiring multiplication. -/
  map_mul' : ∀ a b, toFun (a * b) = toFun a * toFun b
  /-- Monotonicity with respect to the preorder on `S`. -/
  monotone' : Monotone toFun

namespace SpectralPoint

variable {S : Type u} [CommSemiring S] [Preorder S]

instance instFunLike : FunLike (SpectralPoint S) S ℝ where
  coe := SpectralPoint.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise convergence topology on `SpectralPoint S`, induced from `S → ℝ`. -/
instance instTopologicalSpace : TopologicalSpace (SpectralPoint S) :=
  TopologicalSpace.induced (fun φ : SpectralPoint S ↦ (φ : S → ℝ)) inferInstance

theorem continuous_eval (a : S) : Continuous (fun φ : SpectralPoint S ↦ φ a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem apply_nonneg (φ : SpectralPoint S) (a : S) : 0 ≤ φ a := φ.nonneg' a

@[simp]
theorem map_zero (φ : SpectralPoint S) : φ 0 = 0 := φ.map_zero'

@[simp]
theorem map_one (φ : SpectralPoint S) : φ 1 = 1 := φ.map_one'

@[simp]
theorem map_add (φ : SpectralPoint S) (a b : S) : φ (a + b) = φ a + φ b := φ.map_add' a b

@[simp]
theorem map_mul (φ : SpectralPoint S) (a b : S) : φ (a * b) = φ a * φ b := φ.map_mul' a b

theorem apply_mono (φ : SpectralPoint S) {a b : S} (h : a ≤ b) : φ a ≤ φ b := φ.monotone' h

@[simp]
theorem map_pow (φ : SpectralPoint S) (a : S) (n : ℕ) : φ (a ^ n) = (φ a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, φ.map_mul, ih]

@[simp]
theorem map_natCast (φ : SpectralPoint S) (n : ℕ) : φ (n : S) = (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, ih]

theorem map_sum {ι : Type*} (φ : SpectralPoint S) (s : Finset ι) (f : ι → S) :
    φ (∑ i ∈ s, f i) = ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, φ.map_add, ih, Finset.sum_insert hi]

theorem apply_pos_of_ne_zero [IsStrassenPreorder S] (φ : SpectralPoint S) {b : S} (hb : b ≠ 0) :
    0 < φ b := by
  obtain ⟨r, hr1, hle⟩ := IsStrassenPreorder.exists_le_natCast_mul (a := 1) hb
  have h1 : (1 : ℝ) ≤ (r : ℝ) * φ b := by
    simpa [φ.map_mul, φ.map_natCast] using φ.apply_mono hle
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  by_contra hnp
  have hle0 : φ b ≤ 0 := not_lt.mp hnp
  have : (r : ℝ) * φ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr_pos.le hle0
  linarith

@[simp]
theorem apply_eq_zero_iff [IsStrassenPreorder S] (φ : SpectralPoint S) {a : S} :
    φ a = 0 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun hne ↦ (φ.apply_pos_of_ne_zero hne).ne' h, fun h ↦ h ▸ φ.map_zero⟩

end SpectralPoint

namespace StrassenPreorder

variable {S : Type u} [CommSemiring S] [Preorder S]

section Basic

variable [IsStrassenPreorder S]

theorem natCast_le_natCast {r s : ℕ} (h : r ≤ s) : (r : S) ≤ (s : S) :=
  (IsStrassenPreorder.natCast_le_natCast_iff r s).mpr h

theorem one_ne_zero_in_strassen : (1 : S) ≠ 0 := by
  intro h10
  have hle : ((1 : ℕ) : S) ≤ ((0 : ℕ) : S) := by simp [h10]
  have := (IsStrassenPreorder.natCast_le_natCast_iff (S := S) 1 0).mp hle
  omega

scoped instance instNontrivial : Nontrivial S :=
  ⟨⟨1, 0, one_ne_zero_in_strassen⟩⟩

/-- Every element in a Strassen preordered semiring is bounded below by `0`. -/
theorem zero_le (x : S) : (0 : S) ≤ x := by
  have h01 : (0 : S) ≤ (1 : S) := by
    simpa using natCast_le_natCast (S := S) (Nat.zero_le 1)
  simpa using IsStrassenPreorder.mul_le_mul_right (0 : S) (1 : S) h01 x

theorem add_le_add_left {a b : S} (hab : a ≤ b) (c : S) : c + a ≤ c + b := by
  simpa [add_comm] using IsStrassenPreorder.add_le_add_right a b hab c

theorem add_le_add {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  (IsStrassenPreorder.add_le_add_right a b hab c).trans (add_le_add_left hcd b)

theorem mul_le_mul_left {a b : S} (hab : a ≤ b) (c : S) : c * a ≤ c * b := by
  simpa [mul_comm] using IsStrassenPreorder.mul_le_mul_right a b hab c

theorem mul_le_mul {a b c d : S} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  (IsStrassenPreorder.mul_le_mul_right a b hab c).trans (mul_le_mul_left hcd b)

theorem pow_le_pow_left {a b : S} (hab : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_le_mul ih hab

theorem sum_le_sum {ι : Type*} {s : Finset ι} {f g : ι → S} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_le_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem single_le_sum {ι : Type*} (s : Finset ι) (f : ι → S) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  have h0 : (0 : S) ≤ ∑ j ∈ s.erase i, f j := by
    simpa using sum_le_sum (s := s.erase i) (f := fun _ ↦ (0 : S)) (g := f)
      (fun j _ ↦ zero_le (f j))
  simpa using add_le_add_left h0 (f i)

/-- **Multiplicative catalyst cancellation**: if `1 ≤ z` and `z * x ≤ z * y`, then
`x ^ L ≤ z * y ^ L` for every `L : ℕ`. -/
theorem catalyst_cancel {z x y : S} (hz : (1 : S) ≤ z) (hxy : z * x ≤ z * y) (L : ℕ) :
    x ^ L ≤ z * y ^ L := by
  have hpow : ∀ n : ℕ, z * x ^ n ≤ z * y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc z * x ^ (n + 1) = (z * x ^ n) * x := by rw [pow_succ, mul_assoc]
        _ ≤ (z * y ^ n) * x := IsStrassenPreorder.mul_le_mul_right _ _ ih x
        _ = (z * x) * y ^ n := by ring
        _ ≤ (z * y) * y ^ n := IsStrassenPreorder.mul_le_mul_right _ _ hxy (y ^ n)
        _ = z * y ^ (n + 1) := by rw [pow_succ]; ring
  calc x ^ L = 1 * x ^ L := (one_mul _).symm
    _ ≤ z * x ^ L := IsStrassenPreorder.mul_le_mul_right 1 z hz (x ^ L)
    _ ≤ z * y ^ L := hpow L

/-! ### Abstract Rank, Asymptotic Rank, and Asymptotic Restriction -/

theorem exists_le_natCast (a : S) : ∃ r : ℕ, a ≤ (r : S) := by
  obtain ⟨r, _, hr⟩ := IsStrassenPreorder.exists_le_natCast_mul (a := a) one_ne_zero_in_strassen
  exact ⟨r, by simpa using hr⟩

/-- The *abstract rank* of `a : S`: the least natural number `r` such that `a ≤ (r : S)`. -/
noncomputable def abstractRank (a : S) : ℕ :=
  sInf {r : ℕ | a ≤ (r : S)}

theorem le_natCast_abstractRank (a : S) : a ≤ (abstractRank a : S) :=
  let ⟨r, hr⟩ := exists_le_natCast a
  Nat.sInf_mem (s := {r : ℕ | a ≤ (r : S)}) ⟨r, hr⟩

theorem abstractRank_le_iff {a : S} {r : ℕ} : abstractRank a ≤ r ↔ a ≤ (r : S) :=
  ⟨fun h ↦ (le_natCast_abstractRank a).trans (natCast_le_natCast h),
    fun h ↦ Nat.sInf_le h⟩

@[simp]
theorem abstractRank_zero : abstractRank (0 : S) = 0 :=
  Nat.eq_zero_of_le_zero (abstractRank_le_iff.mpr (by simp))

@[simp]
theorem abstractRank_natCast (r : ℕ) : abstractRank (r : S) = r :=
  le_antisymm (abstractRank_le_iff.mpr le_rfl)
    ((IsStrassenPreorder.natCast_le_natCast_iff r _).mp (le_natCast_abstractRank (r : S)))

theorem abstractRank_mono {a b : S} (hab : a ≤ b) : abstractRank a ≤ abstractRank b :=
  abstractRank_le_iff.mpr (hab.trans (le_natCast_abstractRank b))

theorem abstractRank_add_le (a b : S) :
    abstractRank (a + b) ≤ abstractRank a + abstractRank b := by
  rw [abstractRank_le_iff, Nat.cast_add]
  exact add_le_add (le_natCast_abstractRank a) (le_natCast_abstractRank b)

theorem abstractRank_mul_le (a b : S) :
    abstractRank (a * b) ≤ abstractRank a * abstractRank b := by
  rw [abstractRank_le_iff, Nat.cast_mul]
  exact mul_le_mul (le_natCast_abstractRank a) (le_natCast_abstractRank b)

theorem submultiplicative_abstractRank_pow (a : S) :
    Submultiplicative (fun n : ℕ ↦ (abstractRank (a ^ n) : ℝ)) := by
  intro m n
  dsimp only
  rw [pow_add, ← Nat.cast_mul]
  exact_mod_cast abstractRank_mul_le (a ^ m) (a ^ n)

/-- The *asymptotic rank* of `a : S`, defined as the Fekete limit
`inf_{n ≥ 1} abstractRank (a ^ n) ^ (1 / n)`. -/
noncomputable def asymptoticRank (a : S) : ℝ :=
  (submultiplicative_abstractRank_pow a).lim

/-- **Fekete convergence for asymptotic rank**: `abstractRank (a ^ n) ^ (1 / n)` converges to
`asymptoticRank a` as `n → ∞`. -/
theorem tendsto_asymptoticRank (a : S) :
    Filter.Tendsto (fun n : ℕ ↦ (abstractRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹)
      Filter.atTop (nhds (asymptoticRank a)) :=
  (submultiplicative_abstractRank_pow a).tendsto_lim fun _ ↦ Nat.cast_nonneg _

theorem asymptoticRank_le_rpow (a : S) {n : ℕ} (hn : n ≠ 0) :
    asymptoticRank a ≤ (abstractRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
  (submultiplicative_abstractRank_pow a).lim_le_rpow (fun _ ↦ Nat.cast_nonneg _) hn

theorem asymptoticRank_nonneg (a : S) : 0 ≤ asymptoticRank a :=
  ge_of_tendsto (tendsto_asymptoticRank a) <| Filter.Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _

@[simp]
theorem asymptoticRank_zero : asymptoticRank (0 : S) = 0 := by
  refine le_antisymm ?_ (asymptoticRank_nonneg 0)
  simpa using asymptoticRank_le_rpow (0 : S) one_ne_zero

theorem spectralPoint_le_abstractRank (φ : SpectralPoint S) (a : S) :
    φ a ≤ (abstractRank a : ℝ) := by
  simpa using φ.apply_mono (le_natCast_abstractRank a)

theorem spectralPoint_le_asymptoticRank (φ : SpectralPoint S) (a : S) :
    φ a ≤ asymptoticRank a := by
  unfold asymptoticRank Submultiplicative.lim
  refine le_csInf
    ⟨(abstractRank (a ^ 1) : ℝ) ^ ((1 : ℕ) : ℝ)⁻¹, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  have hn_pos : 0 < n := Set.mem_Ici.mp hn
  have hpow : (φ a) ^ n ≤ (abstractRank (a ^ n) : ℝ) := by
    rw [← φ.map_pow]
    exact spectralPoint_le_abstractRank φ (a ^ n)
  calc φ a = ((φ a) ^ n) ^ (n : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (φ.apply_nonneg a) hn_pos.ne').symm
    _ ≤ (abstractRank (a ^ n) : ℝ) ^ (n : ℝ)⁻¹ :=
        Real.rpow_le_rpow (pow_nonneg (φ.apply_nonneg a) n) hpow (by positivity)

/-- Compactness of `SpectralPoint S` in the pointwise convergence topology. -/
instance compactSpace_spectralPoint : CompactSpace (SpectralPoint S) := by
  let box : Set (S → ℝ) := Set.pi Set.univ fun a : S ↦ Set.Icc 0 (abstractRank a : ℝ)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K : Set (S → ℝ) :=
    box ∩ ({f | f 0 = 0} ∩ ({f | f 1 = 1} ∩
      ((⋂ (a : S) (b : S), {f | f (a + b) = f a + f b}) ∩
       ((⋂ (a : S) (b : S), {f | f (a * b) = f a * f b}) ∩
        (⋂ (a : S) (b : S) (_ : a ≤ b), {f | f a ≤ f b})))))
  have hclosed_rhs :
      IsClosed ({f : S → ℝ | f 0 = 0} ∩ ({f | f 1 = 1} ∩
        ((⋂ (a : S) (b : S), {f | f (a + b) = f a + f b}) ∩
         ((⋂ (a : S) (b : S), {f | f (a * b) = f a * f b}) ∩
          (⋂ (a : S) (b : S) (_ : a ≤ b), {f | f a ≤ f b}))))) := by
    refine IsClosed.inter (isClosed_eq (continuous_apply 0) continuous_const) ?_
    refine IsClosed.inter (isClosed_eq (continuous_apply 1) continuous_const) ?_
    refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b))) ?_
    refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))) ?_
    exact isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_apply a) (continuous_apply b)
  have hK_compact : IsCompact K := hbox_compact.inter_right hclosed_rhs
  have hrange : Set.range (fun φ : SpectralPoint S ↦ (φ : S → ℝ)) = K := by
    ext f
    constructor
    · rintro ⟨φ, rfl⟩
      refine ⟨fun a _ ↦ ⟨φ.apply_nonneg a, spectralPoint_le_abstractRank φ a⟩,
        φ.map_zero, φ.map_one, ?_, ?_, ?_⟩
      · exact Set.mem_iInter₂.mpr fun a b ↦ φ.map_add a b
      · exact Set.mem_iInter₂.mpr fun a b ↦ φ.map_mul a b
      · exact Set.mem_iInter₂.mpr fun a b ↦ Set.mem_iInter.mpr fun hab ↦ φ.apply_mono hab
    · rintro ⟨hbox, hf0, hf1, hadd, hmul, hmono⟩
      refine ⟨⟨f, fun a ↦ (hbox a (Set.mem_univ a)).1, hf0, hf1,
        fun a b ↦ Set.mem_iInter₂.mp hadd a b,
        fun a b ↦ Set.mem_iInter₂.mp hmul a b,
        fun a b hab ↦ Set.mem_iInter.mp (Set.mem_iInter₂.mp hmono a b) hab⟩, rfl⟩
  have hind : Topology.IsInducing (fun φ : SpectralPoint S ↦ (φ : S → ℝ)) := ⟨rfl⟩
  rw [← isCompact_univ_iff]
  rw [hind.isCompact_iff, Set.image_univ, hrange]
  exact hK_compact

end Basic

/-- **Asymptotic restriction** (`a ≲ b`): there exist positive integers `h n` (`n ≥ 1`) with
`log (h n) / n → 0` such that `a ^ n ≤ (h n : S) * b ^ n` for all sufficiently large `n`. -/
@[expose] def AsymptoticLe (a b : S) : Prop :=
  ∃ h : ℕ → ℕ, (∀ n, 1 ≤ n → 1 ≤ h n) ∧
    Filter.Tendsto (fun n : ℕ ↦ Real.log (h n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) ∧
    ∀ᶠ n in Filter.atTop, a ^ n ≤ (h n : S) * b ^ n

theorem AsymptoticLe.refl (a : S) : AsymptoticLe a a :=
  ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, by simp, Filter.Eventually.of_forall fun _ ↦ by simp⟩

theorem AsymptoticLe.of_le [IsStrassenPreorder S] {a b : S} (hab : a ≤ b) : AsymptoticLe a b :=
  ⟨fun _ ↦ 1, fun _ _ ↦ le_rfl, by simp,
    Filter.Eventually.of_forall fun n ↦ by simpa using pow_le_pow_left hab n⟩

theorem AsymptoticLe.trans [IsStrassenPreorder S] {a b c : S}
    (hab : AsymptoticLe a b) (hbc : AsymptoticLe b c) : AsymptoticLe a c := by
  obtain ⟨h₁, hh₁, hlog₁, hev₁⟩ := hab
  obtain ⟨h₂, hh₂, hlog₂, hev₂⟩ := hbc
  refine ⟨fun n ↦ h₁ n * h₂ n, fun n hn ↦ Nat.mul_le_mul (hh₁ n hn) (hh₂ n hn), ?_, ?_⟩
  · have hcongr : (fun n : ℕ ↦ Real.log ((h₁ n * h₂ n : ℕ) : ℝ) / (n : ℝ)) =ᶠ[Filter.atTop]
        fun n : ℕ ↦ Real.log (h₁ n : ℝ) / (n : ℝ) + Real.log (h₂ n : ℝ) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have p1 : (0 : ℝ) < (h₁ n : ℝ) := by exact_mod_cast hh₁ n hn
      have p2 : (0 : ℝ) < (h₂ n : ℝ) := by exact_mod_cast hh₂ n hn
      rw [Nat.cast_mul, Real.log_mul p1.ne' p2.ne', add_div]
    simpa using (hlog₁.add hlog₂).congr' hcongr.symm
  · filter_upwards [hev₁, hev₂] with n hn₁ hn₂
    calc a ^ n ≤ (h₁ n : S) * b ^ n := hn₁
      _ ≤ (h₁ n : S) * ((h₂ n : S) * c ^ n) := mul_le_mul_left hn₂ _
      _ = ((h₁ n * h₂ n : ℕ) : S) * c ^ n := by rw [Nat.cast_mul, mul_assoc]

theorem AsymptoticLe.spectralPoint_le [IsStrassenPreorder S] {a b : S} (hab : AsymptoticLe a b)
    (φ : SpectralPoint S) : φ a ≤ φ b := by
  obtain ⟨h, hh1, hlog, hev⟩ := hab
  by_cases hb0 : φ b = 0
  · have hb_zero : b = 0 := (φ.apply_eq_zero_iff).mp hb0
    subst hb_zero
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hm := hN (max N 1) (le_max_left N 1)
    have hm_pos : 1 ≤ max N 1 := le_max_right N 1
    rw [zero_pow (by omega), mul_zero] at hm
    have hφ0 : (φ a) ^ (max N 1) ≤ 0 := by
      simpa [φ.map_pow] using φ.apply_mono hm
    have hpow0 : (φ a) ^ (max N 1) = 0 :=
      le_antisymm hφ0 (pow_nonneg (φ.apply_nonneg a) _)
    rw [hb0, eq_zero_of_pow_eq_zero hpow0]
  · have hb_pos : 0 < φ b := lt_of_le_of_ne (φ.apply_nonneg b) (Ne.symm hb0)
    by_cases ha0 : φ a = 0
    · rw [ha0]; exact hb_pos.le
    · have ha_pos : 0 < φ a := lt_of_le_of_ne (φ.apply_nonneg a) (Ne.symm ha0)
      have hdiff : ∀ᶠ n : ℕ in Filter.atTop,
          Real.log (φ a) - Real.log (φ b) ≤ Real.log (h n : ℝ) / (n : ℝ) := by
        filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn hn1
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hh_pos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast (hh1 n hn1)
        have hφn : (φ a) ^ n ≤ (h n : ℝ) * (φ b) ^ n := by
          simpa [φ.map_pow, φ.map_mul, φ.map_natCast] using φ.apply_mono hn
        have hlog_le := Real.log_le_log (pow_pos ha_pos n) hφn
        rw [Real.log_pow, Real.log_mul hh_pos.ne' (pow_pos hb_pos n).ne', Real.log_pow] at hlog_le
        rw [le_div_iff₀ hnR]
        linarith
      have hle0 : Real.log (φ a) - Real.log (φ b) ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds hlog hdiff
      exact (Real.log_le_log_iff ha_pos hb_pos).mp (by linarith)

/-! ### Spectral Duality via `PaperLib.Algebra.Semiring.AsymptoticSpectrum` -/

section DualityProof

variable [IsStrassenPreorder S]

private theorem toSemiringPreorder : SemiringPreorder.IsStrassenPreorder S where
  add_le_add_right a b c hab := IsStrassenPreorder.add_le_add_right a b hab c
  mul_le_mul_right a b c hab := IsStrassenPreorder.mul_le_mul_right a b hab c
  zero_le := zero_le
  natCast_le_iff := IsStrassenPreorder.natCast_le_natCast_iff
  exists_le_natCast := exists_le_natCast
  le_zero_or_exists_one_le x := by
    by_cases hx : x = 0
    · exact Or.inl (hx ▸ le_rfl)
    · exact Or.inr (IsStrassenPreorder.exists_le_natCast_mul (a := 1) hx)

private def spectralPointOfRingHom (φ : S →+* ℝ)
    (hφ : φ ∈ SemiringPreorder.asymptoticSpectrum S) : SpectralPoint S where
  toFun := φ
  nonneg' := have := toSemiringPreorder (S := S); SemiringPreorder.apply_nonneg hφ
  map_zero' := φ.map_zero
  map_one' := φ.map_one
  map_add' := φ.map_add
  map_mul' := φ.map_mul
  monotone' _ _ hab := (SemiringPreorder.mem_asymptoticSpectrum_iff.mp hφ) hab

private lemma semiringPreorder_asymptoticRank_eq (a : S) :
    SemiringPreorder.asymptoticRank a = asymptoticRank a := by
  rw [SemiringPreorder.asymptoticRank_def]
  unfold asymptoticRank Submultiplicative.lim
  congr 1
  ext y
  constructor
  · rintro ⟨n, -, rfl⟩
    refine ⟨n + 1, Set.mem_Ici.mpr (Nat.succ_pos n), ?_⟩
    dsimp only; rw [one_div, SemiringPreorder.abstractRank_def]; rfl
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (Set.mem_Ici.mp hn))
    refine ⟨m, trivial, ?_⟩
    dsimp only; rw [one_div, SemiringPreorder.abstractRank_def]; rfl

/-- **Nonemptiness of the asymptotic spectrum**: every Strassen preordered commutative semiring
admits at least one spectral point. -/
theorem nonempty_spectralPoint : Nonempty (SpectralPoint S) := by
  have := toSemiringPreorder (S := S)
  obtain ⟨φ, hφ⟩ := SemiringPreorder.asymptoticSpectrum_nonempty (S := S)
  exact ⟨spectralPointOfRingHom φ hφ⟩

/-- **Strassen's Asymptotic Restriction Duality**: `AsymptoticLe a b` holds if and only if
`φ a ≤ φ b` for every `φ : SpectralPoint S`. -/
theorem asymptoticLe_iff_forall_le (a b : S) :
    AsymptoticLe a b ↔ ∀ φ : SpectralPoint S, φ a ≤ φ b := by
  refine ⟨fun hab φ ↦ hab.spectralPoint_le φ, fun hall ↦ ?_⟩
  have := toSemiringPreorder (S := S)
  have hspec : ∀ φ ∈ SemiringPreorder.asymptoticSpectrum S, φ a ≤ φ b :=
    fun φ hφ ↦ hall (spectralPointOfRingHom φ hφ)
  obtain ⟨f, hf_sub, hfab⟩ :=
    SemiringPreorder.asymptoticLe_iff.mp
      (SemiringPreorder.asymptoticLe_iff_forall_asymptoticSpectrum.mpr hspec)
  let h : ℕ → ℕ := fun n ↦ max (f n) 1
  have hh1 : ∀ n, 1 ≤ n → 1 ≤ h n := fun _ _ ↦ le_max_right _ _
  have hh_sub : Filter.Tendsto (fun n : ℕ ↦ (h n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 1) :=
    SemiringPreorder.isSubexponentialSeq_iff.mp hf_sub.max_one
  have hlog : Filter.Tendsto (fun n : ℕ ↦ Real.log (h n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    have hcomp : Filter.Tendsto (fun n : ℕ ↦ Real.log ((h n : ℝ) ^ ((1 : ℝ) / (n : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa only [Real.log_one, Function.comp_def] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hh_sub
    refine hcomp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < (h n : ℝ) := by exact_mod_cast hh1 n hn
    rw [Real.log_rpow hpos, one_div_mul_eq_div]
  refine ⟨h, hh1, hlog, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hfab n hn).trans
    (IsStrassenPreorder.mul_le_mul_right _ _ (natCast_le_natCast (le_max_left _ _)) _)

/-- **Strassen's Asymptotic Rank Duality (Attainment Form)**: for every `a : S` satisfying
`a = 0 ∨ (1 : S) ≤ a`, `asymptoticRank a` is the attained maximum of `φ a` over
`φ : SpectralPoint S`. -/
theorem isGreatest_spectralPoint_eval {a : S} (ha : a = 0 ∨ (1 : S) ≤ a) :
    IsGreatest (Set.range fun φ : SpectralPoint S ↦ φ a) (asymptoticRank a) := by
  have := toSemiringPreorder (S := S)
  have ha' : a ≤ 0 ∨ (1 : S) ≤ a := ha.elim (fun h ↦ Or.inl (h ▸ le_rfl)) Or.inr
  obtain ⟨φ, hφ, _, hφ_eq⟩ := SemiringPreorder.exists_mem_asymptoticSpectrum_eq_asymptoticRank ha'
  refine ⟨⟨spectralPointOfRingHom φ hφ, hφ_eq.trans (semiringPreorder_asymptoticRank_eq a)⟩, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  exact spectralPoint_le_asymptoticRank ψ a

/-- **Strassen's Asymptotic Rank Duality (`⨆` Form)**: whenever `a = 0 ∨ (1 : S) ≤ a`,
`asymptoticRank a = ⨆ φ : SpectralPoint S, φ a`. -/
theorem asymptoticRank_eq_iSup {a : S} (ha : a = 0 ∨ (1 : S) ≤ a) :
    asymptoticRank a = ⨆ φ : SpectralPoint S, φ a := by
  have : Nonempty (SpectralPoint S) := nonempty_spectralPoint
  obtain ⟨⟨φ_max, hφ_eq⟩, hmax⟩ := isGreatest_spectralPoint_eval ha
  refine le_antisymm ?_ (ciSup_le fun φ ↦ hmax ⟨φ, rfl⟩)
  rw [← hφ_eq]
  exact le_ciSup ⟨asymptoticRank a, fun _ ⟨φ, h⟩ ↦ h ▸ hmax ⟨φ, rfl⟩⟩ φ_max

end DualityProof

/-! ### Private Non-Vacuity Witness -/

private instance instIsStrassenPreorderNat : IsStrassenPreorder ℕ where
  natCast_le_natCast_iff _ _ := Iff.rfl
  add_le_add_right _ _ hab _ := Nat.add_le_add_right hab _
  mul_le_mul_right _ _ hab _ := Nat.mul_le_mul_right _ hab
  exists_le_natCast_mul {a _} hb :=
    ⟨a + 1, Nat.succ_pos a,
      (Nat.le_succ a).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hb))⟩

example : asymptoticRank (3 : ℕ) = 3 := by
  rw [asymptoticRank_eq_iSup (.inr (by decide : (1 : ℕ) ≤ 3))]
  have : Nonempty (SpectralPoint ℕ) := nonempty_spectralPoint
  have hval : ∀ φ : SpectralPoint ℕ, φ 3 = 3 := fun φ ↦ by simpa using φ.map_natCast 3
  simp_rw [hval, ciSup_const]

end StrassenPreorder

end PaperLib
