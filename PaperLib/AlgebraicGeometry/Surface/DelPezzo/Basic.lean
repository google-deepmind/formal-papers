module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.ModEq
public import TauCeti.LinearAlgebra.BilinearForm.Characteristic

import Mathlib.Tactic.LinearCombination

/-!
# Del Pezzo Hyperbolic Lattices, Characteristic Parity, Degree Bounds, and Cremona Reflections

Blowing up $r$ points in general position in $\mathbb{P}^2$ equips
$M_r := \mathbb{Z} \times (\mathrm{Fin}\,r \to \mathbb{Z})$ with the odd unimodular Lorentzian
bilinear form $B_r((d_1, a_1), (d_2, a_2)) = d_1 d_2 - \sum_i a_1(i) a_2(i)$ and canonical class
$K_r = (-3, \mathbf{1})$ of degree $9 - r$. This foundational submodule defines the lattice
generators, canonical and anticanonical classes, Castelnuovo $(-1)$-classes, primitive ADE
$(-2)$-roots, three-point Cremona reflections, and exceptional incidence graph, and establishes
unimodularity, characteristic parity, the Lagrange–Cauchy–Schwarz identity, negative definiteness
of $K_r^\perp$ and sharp degree bounds for $0 \le r \le 8$, and Cremona reflection isometries.

## Main declarations

* `AlgebraicGeometry.delPezzoHyperplane`, `AlgebraicGeometry.delPezzoExceptional`,
  `AlgebraicGeometry.delPezzoForm`, `AlgebraicGeometry.delPezzoCanonical`,
  `AlgebraicGeometry.delPezzoAnticanonical`, `AlgebraicGeometry.IsDelPezzoMinusOne`,
  `AlgebraicGeometry.delPezzoMinusOneSet`, `AlgebraicGeometry.IsDelPezzoRoot`,
  `AlgebraicGeometry.delPezzoRootSet`, `AlgebraicGeometry.cremonaRoot`,
  `AlgebraicGeometry.cremonaReflection`, `AlgebraicGeometry.cremonaReflectionEquiv`,
  `AlgebraicGeometry.cremonaReflectionIsometryEquiv`, `AlgebraicGeometry.delPezzoIncidenceGraph`,
  `AlgebraicGeometry.delPezzoSignFlip`.
* `AlgebraicGeometry.bijective_delPezzoForm`, `AlgebraicGeometry.nondegenerate_delPezzoForm`,
  `AlgebraicGeometry.delPezzoForm_canonical_modEq_self`,
  `AlgebraicGeometry.isCharacteristic_delPezzoCanonical`,
  `AlgebraicGeometry.lagrange_sum_sq_sub_sq_sum`,
  `AlgebraicGeometry.delPezzoForm_self_le_neg_two_of_mem_orthogonal`,
  `AlgebraicGeometry.degree_bounds_of_isDelPezzoMinusOne`,
  `AlgebraicGeometry.abs_degree_le_three_of_isDelPezzoRoot`,
  `AlgebraicGeometry.isDelPezzoRoot_cremonaRoot`,
  `AlgebraicGeometry.delPezzoForm_cremonaReflection`,
  `AlgebraicGeometry.cremonaReflection_canonical`.
-/

@[expose] public section

namespace AlgebraicGeometry

section LatticeDefs

/-- Plane generator $H_r := (1, 0)$ in $\mathbb{Z} \times (\mathrm{Fin}\,r \to \mathbb{Z})$. -/
def delPezzoHyperplane (r : ℕ) : ℤ × (Fin r → ℤ) := (1, 0)

/-- Definitional unfolding of `delPezzoHyperplane r` as `(1, 0)`. -/
theorem delPezzoHyperplane_def (r : ℕ) : delPezzoHyperplane r = (1, 0) := rfl

/-- The degree coordinate of `delPezzoHyperplane r` is `1`. -/
@[simp, grind =] theorem delPezzoHyperplane_fst (r : ℕ) : (delPezzoHyperplane r).1 = 1 := rfl

/-- The exceptional coordinate tuple of `delPezzoHyperplane r` is `0`. -/
@[simp, grind =] theorem delPezzoHyperplane_snd (r : ℕ) : (delPezzoHyperplane r).2 = 0 := rfl

/-- Exceptional divisor generator $E_{r, i} := (0, \mathbf{e}_i)$ in $\mathbb{I}_{1, r}$. -/
def delPezzoExceptional (r : ℕ) (i : Fin r) : ℤ × (Fin r → ℤ) := (0, Pi.single i 1)

/-- Definitional unfolding of `delPezzoExceptional r i` as `(0, Pi.single i 1)`. -/
theorem delPezzoExceptional_def (r : ℕ) (i : Fin r) :
    delPezzoExceptional r i = (0, Pi.single i 1) := rfl

/-- The degree coordinate of `delPezzoExceptional r i` is `0`. -/
@[simp, grind =] theorem delPezzoExceptional_fst (r : ℕ) (i : Fin r) :
    (delPezzoExceptional r i).1 = 0 := rfl

/-- The exceptional coordinate tuple of `delPezzoExceptional r i` is `Pi.single i 1`. -/
@[simp, grind =] theorem delPezzoExceptional_snd (r : ℕ) (i : Fin r) :
    (delPezzoExceptional r i).2 = Pi.single i 1 := rfl

/-- Del Pezzo Lorentzian bilinear form
$B_r((d_1, a_1), (d_2, a_2)) = d_1 d_2 - \sum_i a_1(i) a_2(i)$. -/
def delPezzoForm (r : ℕ) : LinearMap.BilinForm ℤ (ℤ × (Fin r → ℤ)) :=
  LinearMap.mk₂ ℤ (fun u v ↦ u.1 * v.1 - ∑ i : Fin r, u.2 i * v.2 i)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum]; ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i : Fin r, u.2 i * (c * v.2 i) = c * ∑ i : Fin r, u.2 i * v.2 i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring)

/-- Evaluation formula $B_r(u, v) = u_1 v_1 - \sum_i u_2(i) v_2(i)$ for `delPezzoForm r`. -/
@[simp, grind =] theorem delPezzoForm_apply (r : ℕ) (u v : ℤ × (Fin r → ℤ)) :
    delPezzoForm r u v = u.1 * v.1 - ∑ i : Fin r, u.2 i * v.2 i := rfl

/-- Canonical class $K_r := (-3, \mathbf{1})$ in $\mathbb{I}_{1, r}$. -/
def delPezzoCanonical (r : ℕ) : ℤ × (Fin r → ℤ) := (-3, fun _ ↦ 1)

/-- Definitional unfolding of `delPezzoCanonical r` as `(-3, fun _ ↦ 1)`. -/
theorem delPezzoCanonical_def (r : ℕ) : delPezzoCanonical r = (-3, fun _ ↦ 1) := rfl

/-- The degree coordinate of `delPezzoCanonical r` is `-3`. -/
@[simp, grind =] theorem delPezzoCanonical_fst (r : ℕ) : (delPezzoCanonical r).1 = -3 := rfl

/-- Every exceptional coordinate of `delPezzoCanonical r` is `1`. -/
@[simp, grind =] theorem delPezzoCanonical_snd_apply (r : ℕ) (i : Fin r) :
    (delPezzoCanonical r).2 i = 1 := rfl

/-- Anticanonical class $-K_r := (3, -\mathbf{1})$ in $\mathbb{I}_{1, r}$. -/
def delPezzoAnticanonical (r : ℕ) : ℤ × (Fin r → ℤ) := (3, fun _ ↦ -1)

/-- Definitional unfolding of `delPezzoAnticanonical r` as `(3, fun _ ↦ -1)`. -/
theorem delPezzoAnticanonical_def (r : ℕ) : delPezzoAnticanonical r = (3, fun _ ↦ -1) := rfl

/-- The degree coordinate of `delPezzoAnticanonical r` is `3`. -/
@[simp, grind =] theorem delPezzoAnticanonical_fst (r : ℕ) :
    (delPezzoAnticanonical r).1 = 3 := rfl

/-- Every exceptional coordinate of `delPezzoAnticanonical r` is `-1`. -/
@[simp, grind =] theorem delPezzoAnticanonical_snd_apply (r : ℕ) (i : Fin r) :
    (delPezzoAnticanonical r).2 i = -1 := rfl

/-- The anticanonical class equals the negation of the canonical class: `-K_r`. -/
@[grind =] theorem delPezzoAnticanonical_eq_neg_canonical (r : ℕ) :
    delPezzoAnticanonical r = -delPezzoCanonical r := by ext <;> rfl

/-- Castelnuovo $(-1)$-class predicate $B_r(v, v) = -1 \land B_r(K_r, v) = -1$. -/
def IsDelPezzoMinusOne (r : ℕ) (v : ℤ × (Fin r → ℤ)) : Prop :=
  delPezzoForm r v v = -1 ∧ delPezzoForm r (delPezzoCanonical r) v = -1

/-- Definitional unfolding of `IsDelPezzoMinusOne r v`. -/
theorem isDelPezzoMinusOne_def (r : ℕ) (v : ℤ × (Fin r → ℤ)) :
    IsDelPezzoMinusOne r v =
      (delPezzoForm r v v = -1 ∧ delPezzoForm r (delPezzoCanonical r) v = -1) := rfl

/-- Equivalence characterizing `IsDelPezzoMinusOne r v` by $B_r(v, v) = -1$ and
$B_r(K_r, v) = -1$. -/
@[grind =] theorem isDelPezzoMinusOne_iff {r : ℕ} {v : ℤ × (Fin r → ℤ)} :
    IsDelPezzoMinusOne r v ↔
      delPezzoForm r v v = -1 ∧ delPezzoForm r (delPezzoCanonical r) v = -1 := Iff.rfl

/-- Set $\mathcal{E}(r)$ of Castelnuovo $(-1)$-classes in $\mathbb{I}_{1, r}$. -/
def delPezzoMinusOneSet (r : ℕ) : Set (ℤ × (Fin r → ℤ)) := {v | IsDelPezzoMinusOne r v}

/-- Definitional unfolding of `delPezzoMinusOneSet r`. -/
theorem delPezzoMinusOneSet_def (r : ℕ) :
    delPezzoMinusOneSet r = {v | IsDelPezzoMinusOne r v} := rfl

/-- Membership criterion for `delPezzoMinusOneSet r`. -/
@[simp, grind =] theorem mem_delPezzoMinusOneSet_iff {r : ℕ} {v : ℤ × (Fin r → ℤ)} :
    v ∈ delPezzoMinusOneSet r ↔ IsDelPezzoMinusOne r v := Iff.rfl

/-- Primitive $(-2)$-root predicate $B_r(\alpha, \alpha) = -2 \land B_r(K_r, \alpha) = 0$. -/
def IsDelPezzoRoot (r : ℕ) (α : ℤ × (Fin r → ℤ)) : Prop :=
  delPezzoForm r α α = -2 ∧ delPezzoForm r (delPezzoCanonical r) α = 0

/-- Definitional unfolding of `IsDelPezzoRoot r α`. -/
theorem isDelPezzoRoot_def (r : ℕ) (α : ℤ × (Fin r → ℤ)) :
    IsDelPezzoRoot r α =
      (delPezzoForm r α α = -2 ∧ delPezzoForm r (delPezzoCanonical r) α = 0) := rfl

/-- Equivalence characterizing `IsDelPezzoRoot r α` by $B_r(\alpha, \alpha) = -2$ and
$B_r(K_r, \alpha) = 0$. -/
@[grind =] theorem isDelPezzoRoot_iff {r : ℕ} {α : ℤ × (Fin r → ℤ)} :
    IsDelPezzoRoot r α ↔
      delPezzoForm r α α = -2 ∧ delPezzoForm r (delPezzoCanonical r) α = 0 := Iff.rfl

/-- Set $\Phi(r)$ of primitive $(-2)$-roots in $K_r^\perp \subseteq \mathbb{I}_{1, r}$. -/
def delPezzoRootSet (r : ℕ) : Set (ℤ × (Fin r → ℤ)) := {α | IsDelPezzoRoot r α}

/-- Definitional unfolding of `delPezzoRootSet r`. -/
theorem delPezzoRootSet_def (r : ℕ) : delPezzoRootSet r = {α | IsDelPezzoRoot r α} := rfl

/-- Membership criterion for `delPezzoRootSet r`. -/
@[simp, grind =] theorem mem_delPezzoRootSet_iff {r : ℕ} {α : ℤ × (Fin r → ℤ)} :
    α ∈ delPezzoRootSet r ↔ IsDelPezzoRoot r α := Iff.rfl

/-- Cremona root $\alpha_{i, j, k} := (1, -\mathbf{e}_i - \mathbf{e}_j - \mathbf{e}_k)$. -/
def cremonaRoot (r : ℕ) (i j k : Fin r) : ℤ × (Fin r → ℤ) :=
  (1, -Pi.single i 1 - Pi.single j 1 - Pi.single k 1)

/-- Definitional unfolding of `cremonaRoot r i j k`. -/
theorem cremonaRoot_def (r : ℕ) (i j k : Fin r) :
    cremonaRoot r i j k = (1, -Pi.single i 1 - Pi.single j 1 - Pi.single k 1) := rfl

/-- The degree coordinate of `cremonaRoot r i j k` is `1`. -/
@[simp, grind =] theorem cremonaRoot_fst (r : ℕ) (i j k : Fin r) :
    (cremonaRoot r i j k).1 = 1 := rfl

/-- The exceptional coordinate tuple of `cremonaRoot r i j k`. -/
@[simp, grind =] theorem cremonaRoot_snd (r : ℕ) (i j k : Fin r) :
    (cremonaRoot r i j k).2 = -Pi.single i 1 - Pi.single j 1 - Pi.single k 1 := rfl

/-- Standard three-point Cremona linear reflection
$s_{i, j, k}(v) := v + B_r(v, \alpha_{i, j, k})\,\alpha_{i, j, k}$. -/
def cremonaReflection (r : ℕ) (i j k : Fin r) :
    (ℤ × (Fin r → ℤ)) →ₗ[ℤ] (ℤ × (Fin r → ℤ)) where
  toFun v := v + delPezzoForm r v (cremonaRoot r i j k) • cremonaRoot r i j k
  map_add' _ _ := by simp only [map_add, LinearMap.add_apply, add_smul]; abel
  map_smul' _ _ := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]

/-- Evaluation formula `cremonaReflection r i j k v = v + B_r(v, α_{i,j,k}) • α_{i,j,k}`. -/
@[simp, grind =] theorem cremonaReflection_apply (r : ℕ) (i j k : Fin r)
    (v : ℤ × (Fin r → ℤ)) :
    cremonaReflection r i j k v =
      v + delPezzoForm r v (cremonaRoot r i j k) • cremonaRoot r i j k := rfl

/-- Symmetry of the del Pezzo Lorentzian bilinear form $B_r$. -/
theorem isSymm_delPezzoForm (r : ℕ) : (delPezzoForm r).IsSymm where
  eq u v := by
    simp only [delPezzoForm_apply]
    rw [mul_comm u.1 v.1, Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]

/-- Commutativity $B_r(u, v) = B_r(v, u)$ of `delPezzoForm r`. -/
theorem delPezzoForm_comm (r : ℕ) (u v : ℤ × (Fin r → ℤ)) :
    delPezzoForm r u v = delPezzoForm r v u := (isSymm_delPezzoForm r).eq u v

/-- Exceptional incidence simple graph $\Gamma_r$ on `delPezzoMinusOneSet r`
($u \ne v \land 0 < B_r(u, v)$). -/
def delPezzoIncidenceGraph (r : ℕ) : SimpleGraph (delPezzoMinusOneSet r) where
  Adj u v := u ≠ v ∧ 0 < delPezzoForm r u.val v.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [delPezzoForm_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `delPezzoIncidenceGraph r`. -/
theorem delPezzoIncidenceGraph_def (r : ℕ) (u v : delPezzoMinusOneSet r) :
    (delPezzoIncidenceGraph r).Adj u v = (u ≠ v ∧ 0 < delPezzoForm r u.val v.val) := rfl

/-- Adjacency equivalence in `delPezzoIncidenceGraph r`: `u ≠ v ∧ 0 < B_r(u, v)`. -/
@[simp, grind =] theorem delPezzoIncidenceGraph_adj {r : ℕ} {u v : delPezzoMinusOneSet r} :
    (delPezzoIncidenceGraph r).Adj u v ↔ u ≠ v ∧ 0 < delPezzoForm r u.val v.val := Iff.rfl

end LatticeDefs

section BasicProperties

/-- Involutive $\mathbb{Z}$-linear sign-flip $(d, a) \mapsto (d, -a)$ on $\mathbb{I}_{1, r}$. -/
def delPezzoSignFlip (r : ℕ) : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) where
  toFun v := (v.1, -v.2)
  map_add' u v := Prod.ext rfl (neg_add u.2 v.2)
  map_smul' c v := Prod.ext rfl (smul_neg c v.2).symm
  invFun v := (v.1, -v.2)
  left_inv v := Prod.ext rfl (neg_neg v.2)
  right_inv v := Prod.ext rfl (neg_neg v.2)

/-- Evaluation of `delPezzoSignFlip r` on `v` equals `(v.1, -v.2)`. -/
@[simp, grind =] theorem delPezzoSignFlip_apply (r : ℕ) (v : ℤ × (Fin r → ℤ)) :
    delPezzoSignFlip r v = (v.1, -v.2) := rfl

/-- The inverse of `delPezzoSignFlip r` is `delPezzoSignFlip r` itself. -/
@[simp, grind =] theorem delPezzoSignFlip_symm (r : ℕ) :
    (delPezzoSignFlip r).symm = delPezzoSignFlip r := rfl

/-- Unimodularity of $B_r$: its curried evaluation map into `Module.Dual ℤ` is bijective. -/
theorem bijective_delPezzoForm (r : ℕ) : Function.Bijective (delPezzoForm r) := by
  let inv : Module.Dual ℤ (ℤ × (Fin r → ℤ)) → ℤ × (Fin r → ℤ) :=
    fun φ ↦ delPezzoSignFlip r
      (φ (delPezzoHyperplane r), fun i ↦ φ (delPezzoExceptional r i))
  refine Function.bijective_iff_has_inverse.mpr
    ⟨inv, fun u ↦ ?_, fun φ ↦ LinearMap.ext fun v ↦ ?_⟩
  · ext; · simp [inv, delPezzoHyperplane_def]
    · rename_i i; simp [inv, delPezzoExceptional_def, Pi.single_apply]
  · conv_rhs => rw [show v = v.1 • delPezzoHyperplane r +
        ∑ i : Fin r, v.2 i • delPezzoExceptional r i by
      ext; · simp [Prod.fst_sum]
      · rename_i j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]]
    simp only [inv, delPezzoSignFlip_apply, delPezzoForm_apply, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, sub_neg_eq_add, map_add, map_smul, map_sum, smul_eq_mul]
    exact congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Nondegeneracy of the del Pezzo bilinear form $B_r$. -/
theorem nondegenerate_delPezzoForm (r : ℕ) : (delPezzoForm r).Nondegenerate := by
  have hsep : (delPezzoForm r).SeparatingLeft := fun u hu ↦
    (bijective_delPezzoForm r).1 (LinearMap.ext fun v ↦ by simpa using hu v)
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [delPezzoForm_comm]; exact hv u⟩

/-- Self-intersection $B_r(H_r, H_r) = 1$ of the hyperplane generator. -/
@[grind =] theorem delPezzoForm_hyperplane_self (r : ℕ) :
    delPezzoForm r (delPezzoHyperplane r) (delPezzoHyperplane r) = 1 := by simp

/-- Orthogonality $B_r(H_r, E_{r, i}) = 0$ between hyperplane and exceptional generators. -/
@[grind =] theorem delPezzoForm_hyperplane_exceptional (r : ℕ) (i : Fin r) :
    delPezzoForm r (delPezzoHyperplane r) (delPezzoExceptional r i) = 0 := by simp

/-- Orthogonality $B_r(E_{r, i}, H_r) = 0$ between exceptional and hyperplane generators. -/
@[grind =] theorem delPezzoForm_exceptional_hyperplane (r : ℕ) (i : Fin r) :
    delPezzoForm r (delPezzoExceptional r i) (delPezzoHyperplane r) = 0 := by simp

/-- Pairing $B_r(E_{r, i}, E_{r, j}) = -\delta_{i, j}$ of exceptional divisor generators. -/
@[grind =] theorem delPezzoForm_exceptional_exceptional (r : ℕ) (i j : Fin r) :
    delPezzoForm r (delPezzoExceptional r i) (delPezzoExceptional r j) =
      if i = j then -1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
      Finset.sum_eq_single i (fun b _ hbi ↦ by simp [hbi])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp
  · rw [delPezzoForm_apply, delPezzoExceptional_fst, delPezzoExceptional_snd,
      delPezzoExceptional_snd, Finset.sum_eq_zero fun x _ ↦ by
        by_cases hxi : x = i; · subst hxi; simp [hij]
        · simp [hxi]]; simp [hij]

/-- Canonical self-intersection $B_r(K_r, K_r) = 9 - r$. -/
@[grind =] theorem delPezzoForm_canonical_self (r : ℕ) :
    delPezzoForm r (delPezzoCanonical r) (delPezzoCanonical r) = 9 - (r : ℤ) := by
  simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, mul_one,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- Anticanonical degree $B_r(-K_r, -K_r) = 9 - r$. -/
@[grind =] theorem delPezzoForm_anticanonical_self (r : ℕ) :
    delPezzoForm r (delPezzoAnticanonical r) (delPezzoAnticanonical r) = 9 - (r : ℤ) := by
  simp only [delPezzoAnticanonical_eq_neg_canonical, map_neg, LinearMap.neg_apply, neg_neg,
    delPezzoForm_canonical_self]

/-- The canonical self-intersection $B_r(K_r, K_r) = 9 - r$ is strictly positive iff $r \le 8$. -/
@[grind =] theorem delPezzoForm_canonical_self_pos_iff (r : ℕ) :
    0 < delPezzoForm r (delPezzoCanonical r) (delPezzoCanonical r) ↔ r ≤ 8 := by
  rw [delPezzoForm_canonical_self]; omega

/-- Characteristic parity congruence $B_r(K_r, v) \equiv B_r(v, v) \pmod{2}$. -/
theorem delPezzoForm_canonical_modEq_self (r : ℕ) (v : ℤ × (Fin r → ℤ)) :
    delPezzoForm r (delPezzoCanonical r) v ≡ delPezzoForm r v v [ZMOD 2] := by
  rw [Int.modEq_iff_dvd]
  simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul]
  have hsum : ∑ i : Fin r, v.2 i * v.2 i - ∑ i : Fin r, v.2 i =
      ∑ i : Fin r, v.2 i * (v.2 i - 1) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show v.1 * v.1 - ∑ i : Fin r, v.2 i * v.2 i - (-3 * v.1 - ∑ i : Fin r, v.2 i) =
      v.1 * (v.1 + 1) + 2 * v.1 - ∑ i : Fin r, v.2 i * (v.2 i - 1) by linear_combination -hsum]
  have hdvd : ∀ z : ℤ, (2 : ℤ) ∣ z * (z + 1) := fun z ↦
    even_iff_two_dvd.mp (Int.even_mul_succ_self z)
  exact dvd_sub (dvd_add (hdvd v.1) (dvd_mul_right 2 v.1))
    (Finset.dvd_sum fun i _ ↦ by simpa [sub_add_cancel, mul_comm] using hdvd (v.2 i - 1))

/-- $K_r$ is a characteristic vector of `delPezzoForm r`. -/
theorem isCharacteristic_delPezzoCanonical (r : ℕ) :
    (delPezzoForm r).IsCharacteristic (delPezzoCanonical r) :=
  LinearMap.BilinForm.isCharacteristic_iff.mpr fun v ↦
    Int.modEq_iff_dvd.mp (delPezzoForm_canonical_modEq_self r v).symm

/-- Every exceptional generator $E_{r, i}$ belongs to $\mathcal{E}(r)$. -/
theorem isDelPezzoMinusOne_exceptional (r : ℕ) (i : Fin r) :
    IsDelPezzoMinusOne r (delPezzoExceptional r i) := by
  refine ⟨by rw [delPezzoForm_exceptional_exceptional]; simp, ?_⟩
  have hsum : ∑ x : Fin r, (Pi.single i (1 : ℤ) : Fin r → ℤ) x = 1 := by simp
  rw [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoExceptional_fst, delPezzoExceptional_snd]
  simp [hsum]

/-- Lagrange--Cauchy--Schwarz Diophantine identity:
$2 r \sum_i a(i)^2 - 2 (\sum_i a(i))^2 = \sum_i \sum_j (a(i) - a(j))^2$. -/
theorem lagrange_sum_sq_sub_sq_sum {r : ℕ} (a : Fin r → ℤ) :
    2 * (r : ℤ) * (∑ i : Fin r, a i ^ 2) - 2 * (∑ i : Fin r, a i) ^ 2 =
      ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 := by
  have hexp : ∀ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 =
      (r : ℤ) * a i ^ 2 - 2 * a i * (∑ j : Fin r, a j) + ∑ j : Fin r, a j ^ 2 := fun i ↦ by
    rw [Finset.sum_congr rfl fun j _ ↦ show (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 by
      ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    show ∑ i : Fin r, 2 * a i * (∑ j : Fin r, a j) = 2 * (∑ i : Fin r, a i) ^ 2 by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Cauchy--Schwarz inequality $(\sum_i a(i))^2 \le r \sum_i a(i)^2$ on `Fin r → ℤ`. -/
theorem sq_sum_le_card_mul_sum_sq {r : ℕ} (a : Fin r → ℤ) :
    (∑ i : Fin r, a i) ^ 2 ≤ (r : ℤ) * ∑ i : Fin r, a i ^ 2 := by
  have : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [lagrange_sum_sq_sub_sq_sum a]

/-- Equality in $(\sum_i a(i))^2 \le r \sum_i a(i)^2$ holds iff all coordinates of $a$ coincide. -/
theorem sq_sum_eq_card_mul_sum_sq_iff {r : ℕ} (a : Fin r → ℤ) :
    (∑ i : Fin r, a i) ^ 2 = (r : ℤ) * ∑ i : Fin r, a i ^ 2 ↔
      ∀ i j : Fin r, a i = a j := by
  refine ⟨fun heq i j ↦ ?_, fun hall ↦ ?_⟩
  · have hzero : ∑ x : Fin r, ∑ y : Fin r, (a x - a y) ^ 2 = 0 := by
      linarith [lagrange_sum_sq_sub_sq_sum a]
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      Finset.sum_nonneg fun y _ ↦ sq_nonneg (a x - a y)).mp hzero i (Finset.mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      sq_nonneg (a i - a y)).mp hrow j (Finset.mem_univ j)))
  · have hzero : ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hall i j]; simp
    linarith [lagrange_sum_sq_sub_sq_sum a]

/-- Membership criterion for the canonical orthogonal complement $K_r^\perp$:
$x \in K_r^\perp \iff B_r(K_r, x) = 0$. -/
@[grind =] theorem mem_orthogonal_span_canonical_iff {r : ℕ} {x : ℤ × (Fin r → ℤ)} :
    x ∈ (delPezzoForm r).orthogonal (ℤ ∙ delPezzoCanonical r) ↔
      delPezzoForm r (delPezzoCanonical r) x = 0 := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h ↦ h _ (Submodule.mem_span_singleton_self _), fun h y hy ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
  rw [map_smul, LinearMap.smul_apply, h, smul_zero]

/-- Every vector in $K_r^\perp$ has even self-intersection under $B_r$. -/
theorem even_delPezzoForm_self_of_mem_orthogonal {r : ℕ} {x : ℤ × (Fin r → ℤ)}
    (hx : x ∈ (delPezzoForm r).orthogonal (ℤ ∙ delPezzoCanonical r)) :
    Even (delPezzoForm r x x) :=
  even_iff_two_dvd.mpr (by
    simpa [mem_orthogonal_span_canonical_iff.mp hx] using
      Int.modEq_iff_dvd.mp (delPezzoForm_canonical_modEq_self r x))

/-- For $r \le 8$, every nonzero $x \in K_r^\perp$ satisfies $B_r(x, x) \le -2$. -/
theorem delPezzoForm_self_le_neg_two_of_mem_orthogonal {r : ℕ} (hr : r ≤ 8)
    {x : ℤ × (Fin r → ℤ)}
    (hx : x ∈ (delPezzoForm r).orthogonal (ℤ ∙ delPezzoCanonical r)) (hne : x ≠ 0) :
    delPezzoForm r x x ≤ -2 := by
  obtain ⟨k, hk⟩ := even_delPezzoForm_self_of_mem_orthogonal hx
  have horth : -3 * x.1 - ∑ i : Fin r, x.2 i = 0 := by
    simpa [delPezzoForm_apply] using mem_orthogonal_span_canonical_iff.mp hx
  have hneg : delPezzoForm r x x < 0 := by
    by_cases hd : x.1 = 0
    · have ha_ne : ∃ i : Fin r, x.2 i ≠ 0 := by
        by_contra! hall0; exact hne (Prod.ext hd (funext hall0))
      obtain ⟨i₀, hi₀⟩ := ha_ne
      have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (x.2 i)) (Finset.mem_univ i₀)
      have hi₀_pos : 0 < x.2 i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      have hval : delPezzoForm r x x = -∑ i : Fin r, x.2 i ^ 2 := by
        simp [delPezzoForm_apply, hd, sq]
      omega
    · have hcs := sq_sum_le_card_mul_sum_sq x.2
      rw [show ∑ i : Fin r, x.2 i = -3 * x.1 by omega] at hcs
      have hd2_pos : 0 < x.1 ^ 2 := sq_pos_of_ne_zero hd
      have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
      have hsum_sq_nonneg : 0 ≤ ∑ i : Fin r, x.2 i ^ 2 :=
        Finset.sum_nonneg fun i _ ↦ sq_nonneg (x.2 i)
      have hgt : (r : ℤ) * x.1 ^ 2 < (r : ℤ) * ∑ i : Fin r, x.2 i ^ 2 := by nlinarith
      have hsq_gt : x.1 ^ 2 < ∑ i : Fin r, x.2 i ^ 2 := lt_of_mul_lt_mul_left hgt (by nlinarith)
      have hval : delPezzoForm r x x = x.1 ^ 2 - ∑ i : Fin r, x.2 i ^ 2 := by
        simp [delPezzoForm_apply, sq]
      omega
  omega

/-- Coordinate sums $\sum_i a(i) = 1 - 3 d$ and $\sum_i a(i)^2 = d^2 + 1$ for
$(d, a) \in \mathcal{E}(r)$. -/
theorem sum_and_sum_sq_of_isDelPezzoMinusOne {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hv : IsDelPezzoMinusOne r (d, a)) :
    (∑ i : Fin r, a i = 1 - 3 * d) ∧ (∑ i : Fin r, a i ^ 2 = d ^ 2 + 1) := by
  rcases hv with ⟨hself, hcan⟩
  simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
    ← sq] at hself hcan; exact ⟨by omega, by omega⟩

/-- Quadratic inequality $(9 - r) d^2 - 6 d + (1 - r) \le 0$ for $(d, a) \in \mathcal{E}(r)$. -/
theorem quadratic_le_zero_of_isDelPezzoMinusOne {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hv : IsDelPezzoMinusOne r (d, a)) :
    (9 - (r : ℤ)) * d ^ 2 - 6 * d + (1 - (r : ℤ)) ≤ 0 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hv
  have hcs := sq_sum_le_card_mul_sum_sq a; rw [hs1, hs2] at hcs; linarith

private lemma not_const_sum_eight {a : Fin 8 → ℤ} {S : ℤ}
    (hs1 : ∑ i : Fin 8, a i = S)
    (hs2 : (∑ i : Fin 8, a i) ^ 2 = (8 : ℤ) * ∑ i : Fin 8, a i ^ 2)
    (hmod : ¬ (8 : ℤ) ∣ S) : False := by
  have hall := (sq_sum_eq_card_mul_sum_sq_iff a).mp hs2
  have hconst : ∑ i : Fin 8, a i = 8 * a 0 := by
    rw [Finset.sum_congr rfl fun i _ ↦ hall i 0, Finset.sum_const, Finset.card_fin]; ring
  exact hmod ⟨a 0, by omega⟩

/-- For $0 \le r \le 8$, every $(d, a) \in \mathcal{E}(r)$ satisfies $0 \le d \le 6$. -/
theorem degree_bounds_of_isDelPezzoMinusOne {r : ℕ} (hr : r ≤ 8) {d : ℤ} {a : Fin r → ℤ}
    (hv : IsDelPezzoMinusOne r (d, a)) : 0 ≤ d ∧ d ≤ 6 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoMinusOne hv
  have hq := quadratic_le_zero_of_isDelPezzoMinusOne hv
  have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hbase : d ^ 2 - 6 * d - 7 ≤ (9 - (r : ℤ)) * d ^ 2 - 6 * d + (1 - (r : ℤ)) := by
    linarith [mul_nonneg (show 0 ≤ 8 - (r : ℤ) by omega) (show 0 ≤ d ^ 2 + 1 by positivity)]
  have hd_coarse : -1 ≤ d ∧ d ≤ 7 := ⟨by nlinarith, by nlinarith⟩
  have hne1 : d ≠ -1 := by
    rintro rfl; obtain rfl : r = 8 := by omega
    exact not_const_sum_eight hs1 (by rw [hs1, hs2]; norm_num) (by decide)
  have hne7 : d ≠ 7 := by
    rintro rfl; obtain rfl : r = 8 := by omega
    exact not_const_sum_eight hs1 (by rw [hs1, hs2]; norm_num) (by decide)
  omega

/-- Coordinate sums $\sum_i a(i) = -3 d$ and $\sum_i a(i)^2 = d^2 + 2$ for $(d, a) \in \Phi(r)$. -/
theorem sum_and_sum_sq_of_isDelPezzoRoot {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hα : IsDelPezzoRoot r (d, a)) :
    (∑ i : Fin r, a i = -3 * d) ∧ (∑ i : Fin r, a i ^ 2 = d ^ 2 + 2) := by
  rcases hα with ⟨hself, hcan⟩
  simp only [delPezzoForm_apply, delPezzoCanonical_fst, delPezzoCanonical_snd_apply, one_mul,
    ← sq] at hself hcan; exact ⟨by omega, by omega⟩

/-- Quadratic bound $(9 - r) d^2 \le 2 r$ for $(d, a) \in \Phi(r)$. -/
theorem mul_degree_sq_le_of_isDelPezzoRoot {r : ℕ} {d : ℤ} {a : Fin r → ℤ}
    (hα : IsDelPezzoRoot r (d, a)) : (9 - (r : ℤ)) * d ^ 2 ≤ 2 * (r : ℤ) := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoRoot hα
  have hcs := sq_sum_le_card_mul_sum_sq a; rw [hs1, hs2] at hcs; linarith

/-- For $0 \le r \le 8$, every $(d, a) \in \Phi(r)$ satisfies $|d| \le 3$. -/
theorem abs_degree_le_three_of_isDelPezzoRoot {r : ℕ} (hr : r ≤ 8) {d : ℤ} {a : Fin r → ℤ}
    (hα : IsDelPezzoRoot r (d, a)) : |d| ≤ 3 := by
  obtain ⟨hs1, hs2⟩ := sum_and_sum_sq_of_isDelPezzoRoot hα
  have hq := mul_degree_sq_le_of_isDelPezzoRoot hα
  have hr8 : (r : ℤ) ≤ 8 := by exact_mod_cast hr
  have hd2_le : d ^ 2 ≤ 16 := by
    linarith [mul_nonneg (show 0 ≤ 8 - (r : ℤ) by omega) (sq_nonneg d)]
  have hd_coarse : -4 ≤ d ∧ d ≤ 4 := ⟨by nlinarith, by nlinarith⟩
  have hne4 : d ≠ 4 := by
    rintro rfl; obtain rfl : r = 8 := by omega
    exact not_const_sum_eight hs1 (by rw [hs1, hs2]; norm_num) (by decide)
  have hnem4 : d ≠ -4 := by
    rintro rfl; obtain rfl : r = 8 := by omega
    exact not_const_sum_eight hs1 (by rw [hs1, hs2]; norm_num) (by decide)
  exact abs_le.mpr ⟨by omega, by omega⟩

/-- For pairwise distinct $i, j, k \in \mathrm{Fin}\,r$, $\alpha_{i, j, k} \in \Phi(r)$. -/
theorem isDelPezzoRoot_cremonaRoot {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsDelPezzoRoot r (cremonaRoot r i j k) := by
  have h1 : ∀ x : Fin r, (cremonaRoot r i j k).2 x * (cremonaRoot r i j k).2 x =
      (if x = i then 1 else 0) + (if x = j then 1 else 0) + (if x = k then 1 else 0) := fun x ↦ by
    by_cases hxi : x = i; · subst hxi; simp [cremonaRoot_snd, hij, hik]
    · by_cases hxj : x = j; · subst hxj; simp [cremonaRoot_snd, hxi, hjk]
      · by_cases hxk : x = k; · subst hxk; simp [cremonaRoot_snd, hxi, hxj]
        · simp [cremonaRoot_snd, hxi, hxj, hxk]
  have hsq : ∑ x : Fin r, (cremonaRoot r i j k).2 x * (cremonaRoot r i j k).2 x = 3 := by
    rw [Finset.sum_congr rfl fun x _ ↦ h1 x, Finset.sum_add_distrib, Finset.sum_add_distrib]; simp
  have hlin : ∑ x : Fin r, (cremonaRoot r i j k).2 x = -3 := by
    simp [cremonaRoot_snd, Finset.sum_sub_distrib]
  rw [isDelPezzoRoot_iff, delPezzoForm_apply, delPezzoForm_apply, cremonaRoot_fst,
    delPezzoCanonical_fst]
  simp only [delPezzoCanonical_snd_apply, one_mul]; rw [hsq, hlin]; exact ⟨by ring, by ring⟩

/-- For pairwise distinct indices $i, j, k$, the Cremona reflection $s_{i, j, k}$ is involutive. -/
theorem cremonaReflection_involutive {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Involutive (cremonaReflection r i j k) := fun v ↦ by
  simp only [cremonaReflection_apply, map_add, map_smul,
    (isDelPezzoRoot_cremonaRoot hij hik hjk).1]; module

/-- Endomorphism involution $s_{i, j, k} \circ s_{i, j, k} = \mathrm{id}$ for pairwise distinct
$i, j, k$. -/
@[simp] theorem cremonaReflection_comp_self {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (cremonaReflection r i j k).comp (cremonaReflection r i j k) = LinearMap.id :=
  LinearMap.ext (cremonaReflection_involutive hij hik hjk)

/-- For pairwise distinct indices $i, j, k$, the Cremona reflection preserves $B_r$. -/
theorem delPezzoForm_cremonaReflection {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (u v : ℤ × (Fin r → ℤ)) :
    delPezzoForm r (cremonaReflection r i j k u) (cremonaReflection r i j k v) =
      delPezzoForm r u v := by
  have hsymm : delPezzoForm r (cremonaRoot r i j k) v = delPezzoForm r v (cremonaRoot r i j k) :=
    delPezzoForm_comm r _ _
  simp only [cremonaReflection_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    (isDelPezzoRoot_cremonaRoot hij hik hjk).1, hsymm, smul_eq_mul]; ring

/-- Bundled $\mathbb{Z}$-linear equivalence induced by `cremonaReflection r i j k`. -/
def cremonaReflectionEquiv {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (ℤ × (Fin r → ℤ)) where
  toLinearMap := cremonaReflection r i j k
  invFun := cremonaReflection r i j k
  left_inv := cremonaReflection_involutive hij hik hjk
  right_inv := cremonaReflection_involutive hij hik hjk

/-- Evaluation of `cremonaReflectionEquiv` coincides with `cremonaReflection`. -/
@[simp, grind =] theorem cremonaReflectionEquiv_apply {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : ℤ × (Fin r → ℤ)) :
    cremonaReflectionEquiv hij hik hjk v = cremonaReflection r i j k v := rfl

/-- The inverse of `cremonaReflectionEquiv` is `cremonaReflectionEquiv` itself. -/
@[simp, grind =] theorem cremonaReflectionEquiv_symm {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (cremonaReflectionEquiv hij hik hjk).symm = cremonaReflectionEquiv hij hik hjk :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Bundled bilinear-form isometry equivalence induced by a three-point Cremona reflection. -/
def cremonaReflectionIsometryEquiv {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (delPezzoForm r).IsometryEquiv (delPezzoForm r) where
  toLinearEquiv := cremonaReflectionEquiv hij hik hjk
  map_app' := delPezzoForm_cremonaReflection hij hik hjk

/-- Evaluation of `cremonaReflectionIsometryEquiv` coincides with `cremonaReflection`. -/
@[simp, grind =] theorem cremonaReflectionIsometryEquiv_apply {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : ℤ × (Fin r → ℤ)) :
    cremonaReflectionIsometryEquiv hij hik hjk v = cremonaReflection r i j k v := rfl

/-- For pairwise distinct $i, j, k$, the Cremona reflection $s_{i, j, k}$ fixes $K_r$. -/
theorem cremonaReflection_canonical {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cremonaReflection r i j k (delPezzoCanonical r) = delPezzoCanonical r := by
  rw [cremonaReflection_apply, (isDelPezzoRoot_cremonaRoot hij hik hjk).2, zero_smul, add_zero]

/-- For pairwise distinct $i, j, k$, the Cremona reflection $s_{i, j, k}$ preserves
`IsDelPezzoMinusOne r`. -/
@[grind =] theorem isDelPezzoMinusOne_cremonaReflection_iff {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (v : ℤ × (Fin r → ℤ)) :
    IsDelPezzoMinusOne r (cremonaReflection r i j k v) ↔ IsDelPezzoMinusOne r v := by
  have hiso2 := delPezzoForm_cremonaReflection hij hik hjk (delPezzoCanonical r) v
  rw [cremonaReflection_canonical hij hik hjk] at hiso2
  rw [isDelPezzoMinusOne_iff, isDelPezzoMinusOne_iff,
    delPezzoForm_cremonaReflection hij hik hjk v v, hiso2]

/-- For pairwise distinct $i, j, k$, the Cremona reflection $s_{i, j, k}$ preserves
`IsDelPezzoRoot r`. -/
@[grind =] theorem isDelPezzoRoot_cremonaReflection_iff {r : ℕ} {i j k : Fin r}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (α : ℤ × (Fin r → ℤ)) :
    IsDelPezzoRoot r (cremonaReflection r i j k α) ↔ IsDelPezzoRoot r α := by
  have hiso2 := delPezzoForm_cremonaReflection hij hik hjk (delPezzoCanonical r) α
  rw [cremonaReflection_canonical hij hik hjk] at hiso2
  rw [isDelPezzoRoot_iff, isDelPezzoRoot_iff,
    delPezzoForm_cremonaReflection hij hik hjk α α, hiso2]

end BasicProperties

end AlgebraicGeometry
