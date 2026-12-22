module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Rank-1 Constraint Systems and Quadratic Arithmetic Programs

Formalizes rank-1 constraint systems (`Computability.RankOneCS`) over commutative semirings and
quadratic arithmetic programs (`Computability.QuadraticArithProgram`) over fields under standard
Lean axioms, establishes Lagrange-interpolation compilation from `RankOneCS` to
`QuadraticArithProgram` (`Computability.RankOneCS.toQAP`), proves the fundamental algebraic
equivalence between constraint satisfaction, vanishing-polynomial divisibility, and degree-bounded
quotient witness existence (`Computability.RankOneCS.satisfies_iff_vanishingPoly_dvd`,
`Computability.RankOneCS.satisfies_iff_exists_quotient`), and provides a concrete finite-field
non-vacuity instance (`Computability.nonZeroQuadResCS`) separating satisfiable and unsatisfiable
public inputs over `ZMod 5`.

## Main declarations

- **Rank-1 constraint systems and wire indexing**:
  `Computability.RankOneCS`, `Computability.RankOneCS.pubIdx`, `Computability.RankOneCS.witIdx`,
  `Computability.RankOneCS.fullVec`, `Computability.RankOneCS.sum_univ_eq`,
  `Computability.RankOneCS.Satisfies`, `Computability.RankOneCS.relation`,
  `Computability.RankOneCS.language`.
- **Quadratic arithmetic programs and vanishing polynomials**:
  `Computability.QuadraticArithProgram`, `Computability.QuadraticArithProgram.vanishingPoly`,
  `Computability.QuadraticArithProgram.monic_vanishingPoly`,
  `Computability.QuadraticArithProgram.natDegree_vanishingPoly`,
  `Computability.QuadraticArithProgram.eval_vanishingPoly_pts`,
  `Computability.QuadraticArithProgram.eval_vanishingPoly_ne_zero_of_forall_ne`,
  `Computability.QuadraticArithProgram.vanishingPoly_dvd_iff_forall_eval_eq_zero`,
  `Computability.QuadraticArithProgram.aPoly`, `Computability.QuadraticArithProgram.bPoly`,
  `Computability.QuadraticArithProgram.cPoly`, `Computability.QuadraticArithProgram.targetPoly`.
- **Lagrange compilation and R1CS--QAP equivalence**:
  `Computability.RankOneCS.toQAP`, `Computability.RankOneCS.eval_toQAP_uPoly_pts`,
  `Computability.RankOneCS.eval_toQAP_vPoly_pts`, `Computability.RankOneCS.eval_toQAP_wPoly_pts`,
  `Computability.RankOneCS.degree_toQAP_uPoly_lt`,
  `Computability.RankOneCS.natDegree_toQAP_uPoly_lt`,
  `Computability.RankOneCS.degree_toQAP_targetPoly_lt`,
  `Computability.RankOneCS.satisfies_iff_vanishingPoly_dvd`,
  `Computability.RankOneCS.satisfies_iff_exists_quotient`.
- **Concrete finite-field non-vacuity instance**:
  `Computability.nonZeroQuadResCS`, `Computability.nonZeroQuadResCS_satisfies_four`,
  `Computability.four_mem_nonZeroQuadResCS_language`,
  `Computability.not_satisfies_nonZeroQuadResCS_two`,
  `Computability.not_satisfies_nonZeroQuadResCS_zero`,
  `Computability.two_notMem_nonZeroQuadResCS_language`.

## Source correspondence

- R. Gennaro, C. Gentry, B. Parno, and M. Raykova, "Quadratic Span Programs and Succinct NIZKs
  without PCPs," *Advances in Cryptology -- EUROCRYPT 2013*, Lecture Notes in Computer Science,
  vol. 7881, pp. 626--645, Springer, 2013.
- J. Groth, "On the Size of Pairing-Based Non-interactive Arguments," *Advances in Cryptology --
  EUROCRYPT 2016*, Lecture Notes in Computer Science, vol. 9666, pp. 305--326, Springer, 2016.

## References

* Sriram Nagaraj, *Joint Lyapunov Certificates for K-Agent Generative AI Governance: Stochastic
  Stability, Emergent Ensemble Risk, and Zero-Knowledge Governance Attestation*,
  arXiv:2608.09087 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace Computability

open scoped Matrix

/-! ### Section 1: Rank-1 Constraint Systems and Full Wire Vectors -/

/-- A rank-1 constraint system ($\mathrm{R1CS}$) over a coefficient type `R` with `m` bilinear
constraints, `nPub` public-input wires, and `nWit` private-witness wires, acting on the full wire
vector of length `1 + nPub + nWit` (with index `0` reserved for the constant wire `1`). -/
@[ext]
structure RankOneCS (R : Type u) (m nPub nWit : ℕ) where
  /-- Left linear-combination matrix of shape `m × (1 + nPub + nWit)`. -/
  matU : Matrix (Fin m) (Fin (1 + nPub + nWit)) R
  /-- Right linear-combination matrix of shape `m × (1 + nPub + nWit)`. -/
  matV : Matrix (Fin m) (Fin (1 + nPub + nWit)) R
  /-- Output linear-combination matrix of shape `m × (1 + nPub + nWit)`. -/
  matW : Matrix (Fin m) (Fin (1 + nPub + nWit)) R

namespace RankOneCS

/-- Wire index in `Fin (1 + nPub + nWit)` corresponding to the `i`-th public input wire. -/
def pubIdx {nPub nWit : ℕ} (i : Fin nPub) : Fin (1 + nPub + nWit) := ⟨1 + i.val, by omega⟩

/-- Wire index in `Fin (1 + nPub + nWit)` corresponding to the `j`-th private witness wire. -/
def witIdx {nPub nWit : ℕ} (j : Fin nWit) : Fin (1 + nPub + nWit) := ⟨1 + nPub + j.val, by omega⟩

theorem pubIdx_def {nPub nWit : ℕ} (i : Fin nPub) :
    pubIdx (nWit := nWit) i = ⟨1 + i.val, by omega⟩ := by rfl

theorem witIdx_def {nPub nWit : ℕ} (j : Fin nWit) :
    witIdx (nPub := nPub) j = ⟨1 + nPub + j.val, by omega⟩ := by rfl

@[simp, grind =]
theorem val_pubIdx {nPub nWit : ℕ} (i : Fin nPub) :
    (pubIdx (nWit := nWit) i).val = 1 + i.val := by rfl

@[simp, grind =]
theorem val_witIdx {nPub nWit : ℕ} (j : Fin nWit) :
    (witIdx (nPub := nPub) j).val = 1 + nPub + j.val := by rfl

/-- Public wire index embedding is injective. -/
theorem pubIdx_injective {nPub nWit : ℕ} :
    Function.Injective (pubIdx (nPub := nPub) (nWit := nWit)) := by
  intro i₁ i₂ h; ext
  have hval := congrArg Fin.val h; simp only [val_pubIdx] at hval; omega

@[simp, grind =]
theorem pubIdx_inj {nPub nWit : ℕ} {i₁ i₂ : Fin nPub} :
    pubIdx (nWit := nWit) i₁ = pubIdx i₂ ↔ i₁ = i₂ :=
  pubIdx_injective.eq_iff

/-- Witness wire index embedding is injective. -/
theorem witIdx_injective {nPub nWit : ℕ} :
    Function.Injective (witIdx (nPub := nPub) (nWit := nWit)) := by
  intro j₁ j₂ h; ext
  have hval := congrArg Fin.val h; simp only [val_witIdx] at hval; omega

@[simp, grind =]
theorem witIdx_inj {nPub nWit : ℕ} {j₁ j₂ : Fin nWit} :
    witIdx (nPub := nPub) j₁ = witIdx j₂ ↔ j₁ = j₂ :=
  witIdx_injective.eq_iff

@[simp]
theorem pubIdx_ne_zero {nPub nWit : ℕ} (i : Fin nPub) : pubIdx (nWit := nWit) i ≠ 0 := by
  intro h; have hval := congrArg Fin.val h; simp only [val_pubIdx, Fin.val_zero] at hval; omega

@[simp]
theorem zero_ne_pubIdx {nPub nWit : ℕ} (i : Fin nPub) :
    (0 : Fin (1 + nPub + nWit)) ≠ pubIdx i :=
  (pubIdx_ne_zero i).symm

@[simp]
theorem witIdx_ne_zero {nPub nWit : ℕ} (j : Fin nWit) : witIdx (nPub := nPub) j ≠ 0 := by
  intro h; have hval := congrArg Fin.val h; simp only [val_witIdx, Fin.val_zero] at hval; omega

@[simp]
theorem zero_ne_witIdx {nPub nWit : ℕ} (j : Fin nWit) :
    (0 : Fin (1 + nPub + nWit)) ≠ witIdx j :=
  (witIdx_ne_zero j).symm

/-- Public and witness wire index ranges are disjoint. -/
@[simp]
theorem pubIdx_ne_witIdx {nPub nWit : ℕ} (i : Fin nPub) (j : Fin nWit) :
    pubIdx (nWit := nWit) i ≠ witIdx (nPub := nPub) j := by
  intro h; have hval := congrArg Fin.val h; simp only [val_pubIdx, val_witIdx] at hval; omega

@[simp]
theorem witIdx_ne_pubIdx {nPub nWit : ℕ} (j : Fin nWit) (i : Fin nPub) :
    witIdx (nPub := nPub) j ≠ pubIdx (nWit := nWit) i :=
  (pubIdx_ne_witIdx i j).symm

/-- Full wire assignment `z = (1, x, w) : Fin (1 + nPub + nWit) → R` placing `1` at index `0`,
public inputs `x` on `pubIdx`, and witness entries `w` on `witIdx`. -/
def fullVec {R : Type u} [One R] {nPub nWit : ℕ}
    (x : Fin nPub → R) (w : Fin nWit → R) (k : Fin (1 + nPub + nWit)) : R :=
  if h0 : k.val = 0 then 1
  else if h1 : k.val < 1 + nPub then x ⟨k.val - 1, by omega⟩
  else w ⟨k.val - (1 + nPub), by omega⟩

theorem fullVec_def {R : Type u} [One R] {nPub nWit : ℕ}
    (x : Fin nPub → R) (w : Fin nWit → R) :
    fullVec x w = fun k : Fin (1 + nPub + nWit) ↦
      if h0 : k.val = 0 then 1
      else if h1 : k.val < 1 + nPub then x ⟨k.val - 1, by omega⟩
      else w ⟨k.val - (1 + nPub), by omega⟩ := by rfl

@[simp, grind =]
theorem fullVec_zero {R : Type u} [One R] {nPub nWit : ℕ}
    (x : Fin nPub → R) (w : Fin nWit → R) : fullVec x w 0 = 1 := by
  simp [fullVec]

@[simp, grind =]
theorem fullVec_pubIdx {R : Type u} [One R] {nPub nWit : ℕ}
    (x : Fin nPub → R) (w : Fin nWit → R) (i : Fin nPub) :
    fullVec x w (pubIdx i) = x i := by
  dsimp only [fullVec]
  split_ifs with h0 h1
  · simp only [val_pubIdx] at h0; omega
  · congr 1; ext; simp
  · simp only [val_pubIdx] at h1; omega

@[simp, grind =]
theorem fullVec_witIdx {R : Type u} [One R] {nPub nWit : ℕ}
    (x : Fin nPub → R) (w : Fin nWit → R) (j : Fin nWit) :
    fullVec x w (witIdx j) = w j := by
  dsimp only [fullVec]
  split_ifs with h0 h1
  · simp only [val_witIdx] at h0; omega
  · simp only [val_witIdx] at h1; omega
  · congr 1; ext; simp

/-- Decomposition of a sum over all `1 + nPub + nWit` wires into the constant wire `0`, public
input wires `pubIdx i`, and private witness wires `witIdx j`. -/
theorem sum_univ_eq {M : Type v} [AddCommMonoid M] {nPub nWit : ℕ}
    (f : Fin (1 + nPub + nWit) → M) :
    (∑ k : Fin (1 + nPub + nWit), f k) =
      f 0 + (∑ i : Fin nPub, f (pubIdx i)) + ∑ j : Fin nWit, f (witIdx j) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]; rfl

/-- Satisfaction of an $\mathrm{R1CS}$ instance `cs` by public input `x` and private witness `w`:
every constraint row `q` satisfies `(U z)_q * (V z)_q = (W z)_q` for `z = fullVec x w`. -/
def Satisfies {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    (cs : RankOneCS R m nPub nWit) (x : Fin nPub → R) (w : Fin nWit → R) : Prop :=
  ∀ q : Fin m,
    (cs.matU *ᵥ fullVec x w) q * (cs.matV *ᵥ fullVec x w) q = (cs.matW *ᵥ fullVec x w) q

theorem satisfies_def {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    (cs : RankOneCS R m nPub nWit) (x : Fin nPub → R) (w : Fin nWit → R) :
    cs.Satisfies x w =
      (∀ q : Fin m,
        (cs.matU *ᵥ fullVec x w) q * (cs.matV *ᵥ fullVec x w) q =
          (cs.matW *ᵥ fullVec x w) q) := by rfl

@[simp, grind =]
theorem satisfies_iff {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    {cs : RankOneCS R m nPub nWit} {x : Fin nPub → R} {w : Fin nWit → R} :
    cs.Satisfies x w ↔
      ∀ q : Fin m,
        (cs.matU *ᵥ fullVec x w) q * (cs.matV *ᵥ fullVec x w) q =
          (cs.matW *ᵥ fullVec x w) q := by rfl

/-- Binary witness relation `{(x, w) | cs.Satisfies x w}` defined by an $\mathrm{R1CS}$ instance. -/
def relation {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    (cs : RankOneCS R m nPub nWit) : Set ((Fin nPub → R) × (Fin nWit → R)) :=
  {p | cs.Satisfies p.1 p.2}

theorem relation_def {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    (cs : RankOneCS R m nPub nWit) : cs.relation = {p | cs.Satisfies p.1 p.2} := by rfl

@[simp, grind =]
theorem mem_relation {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    {cs : RankOneCS R m nPub nWit} {p : (Fin nPub → R) × (Fin nWit → R)} :
    p ∈ cs.relation ↔ cs.Satisfies p.1 p.2 := by rfl

/-- Existentially quantified public-input language `{x | ∃ w, cs.Satisfies x w}` of `cs`. -/
def language {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    (cs : RankOneCS R m nPub nWit) : Set (Fin nPub → R) :=
  {x | ∃ w, cs.Satisfies x w}

theorem language_def {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    (cs : RankOneCS R m nPub nWit) : cs.language = {x | ∃ w, cs.Satisfies x w} := by rfl

@[simp, grind =]
theorem mem_language {R : Type u} [CommSemiring R] {m nPub nWit : ℕ}
    {cs : RankOneCS R m nPub nWit} {x : Fin nPub → R} :
    x ∈ cs.language ↔ ∃ w, cs.Satisfies x w := by rfl

end RankOneCS

/-! ### Section 2: Quadratic Arithmetic Programs and Vanishing Polynomials -/

/-- A quadratic arithmetic program ($\mathrm{QAP}$) over a field `F` with `m` distinct evaluation
nodes `pts : Fin m ↪ F` and wire polynomial families `uPoly`, `vPoly`, `wPoly` indexed by the
`1 + nPub + nWit` circuit wires. -/
@[ext]
structure QuadraticArithProgram (F : Type u) [Field F] (m nPub nWit : ℕ) where
  /-- Distinct evaluation domain nodes $\mathrm{pts} : \mathrm{Fin}\;m \hookrightarrow F$. -/
  pts : Fin m ↪ F
  /-- Left wire polynomials $u_k(X) \in F[X]$ indexed by wire `k`. -/
  uPoly : Fin (1 + nPub + nWit) → Polynomial F
  /-- Right wire polynomials $v_k(X) \in F[X]$ indexed by wire `k`. -/
  vPoly : Fin (1 + nPub + nWit) → Polynomial F
  /-- Output wire polynomials $w_k(X) \in F[X]$ indexed by wire `k`. -/
  wPoly : Fin (1 + nPub + nWit) → Polynomial F

namespace QuadraticArithProgram

section
variable {F : Type u} [Field F] {m nPub nWit : ℕ}

/-- Monic vanishing polynomial $t(X) = \prod_{q : \mathrm{Fin}\;m} (X - \mathrm{pts}(q))$ of the
evaluation domain of `qap`. -/
noncomputable def vanishingPoly (qap : QuadraticArithProgram F m nPub nWit) : Polynomial F :=
  ∏ q : Fin m, (Polynomial.X - Polynomial.C (qap.pts q))

theorem vanishingPoly_def (qap : QuadraticArithProgram F m nPub nWit) :
    qap.vanishingPoly = ∏ q : Fin m, (Polynomial.X - Polynomial.C (qap.pts q)) := by rfl

private lemma vanishingPoly_eq_nodal (qap : QuadraticArithProgram F m nPub nWit) :
    qap.vanishingPoly = Lagrange.nodal Finset.univ qap.pts :=
  (Lagrange.nodal_eq Finset.univ qap.pts).symm

/-- The vanishing polynomial of a quadratic arithmetic program is monic. -/
theorem monic_vanishingPoly (qap : QuadraticArithProgram F m nPub nWit) :
    qap.vanishingPoly.Monic := by
  rw [vanishingPoly_eq_nodal]; exact Lagrange.nodal_monic

/-- The vanishing polynomial of a quadratic arithmetic program is nonzero. -/
theorem vanishingPoly_ne_zero (qap : QuadraticArithProgram F m nPub nWit) :
    qap.vanishingPoly ≠ 0 :=
  qap.monic_vanishingPoly.ne_zero

/-- The vanishing polynomial has `natDegree` equal to the number `m` of evaluation nodes. -/
@[simp, grind =]
theorem natDegree_vanishingPoly (qap : QuadraticArithProgram F m nPub nWit) :
    qap.vanishingPoly.natDegree = m := by
  rw [vanishingPoly_eq_nodal, Lagrange.natDegree_nodal, Finset.card_univ, Fintype.card_fin]

/-- The vanishing polynomial has `degree` equal to `(m : WithBot ℕ)`. -/
@[simp, grind =]
theorem degree_vanishingPoly (qap : QuadraticArithProgram F m nPub nWit) :
    qap.vanishingPoly.degree = m := by
  rw [vanishingPoly_eq_nodal, Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin]

/-- Explicit product formula for evaluating `vanishingPoly` at any field element `τ : F`. -/
theorem eval_vanishingPoly (qap : QuadraticArithProgram F m nPub nWit) (τ : F) :
    qap.vanishingPoly.eval τ = ∏ q : Fin m, (τ - qap.pts q) := by
  rw [vanishingPoly_eq_nodal, Lagrange.eval_nodal]

/-- The vanishing polynomial evaluates to `0` at every domain node `qap.pts q`. -/
@[simp, grind =]
theorem eval_vanishingPoly_pts (qap : QuadraticArithProgram F m nPub nWit) (q : Fin m) :
    qap.vanishingPoly.eval (qap.pts q) = 0 := by
  rw [vanishingPoly_eq_nodal]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ q)

/-- Outside `qap.pts`, `vanishingPoly` evaluates to a nonzero field element. -/
theorem eval_vanishingPoly_ne_zero_of_forall_ne (qap : QuadraticArithProgram F m nPub nWit)
    {τ : F} (h : ∀ q : Fin m, τ ≠ qap.pts q) : qap.vanishingPoly.eval τ ≠ 0 := by
  rw [vanishingPoly_eq_nodal]; exact Lagrange.eval_nodal_not_at_node fun q _ ↦ h q

private lemma prod_X_sub_C_dvd_of_forall_eval_eq_zero (pts : Fin m ↪ F) {P : Polynomial F}
    (s : Finset (Fin m)) (hP : ∀ q ∈ s, P.eval (pts q) = 0) :
    (∏ q ∈ s, (Polynomial.X - Polynomial.C (pts q))) ∣ P := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨Q, hQ⟩ := ih fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have ha0 : P.eval (pts a) = 0 := hP a (Finset.mem_insert_self a s)
    rw [hQ, Polynomial.eval_mul, Polynomial.eval_prod] at ha0
    have hprod_ne : (∏ q ∈ s, (pts a - pts q)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ sub_ne_zero.mpr fun heq ↦ ?_
      exact ha (pts.injective heq ▸ hq)
    have hsimp :
        (∏ q ∈ s, (Polynomial.X - Polynomial.C (pts q)).eval (pts a)) =
          ∏ q ∈ s, (pts a - pts q) :=
      Finset.prod_congr rfl fun q _ ↦ by simp
    rw [hsimp] at ha0
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr ((mul_eq_zero.mp ha0).resolve_left hprod_ne)
    exact ⟨R, by rw [Finset.prod_insert ha, hQ, hR]; ring⟩

/-- The vanishing polynomial `qap.vanishingPoly` divides `P` if and only if `P` vanishes at every
evaluation node `qap.pts q`. -/
theorem vanishingPoly_dvd_iff_forall_eval_eq_zero (qap : QuadraticArithProgram F m nPub nWit)
    {P : Polynomial F} :
    qap.vanishingPoly ∣ P ↔ ∀ q : Fin m, P.eval (qap.pts q) = 0 := by
  refine ⟨?_, fun hP ↦ prod_X_sub_C_dvd_of_forall_eval_eq_zero qap.pts Finset.univ fun q _ ↦ hP q⟩
  rintro ⟨Q, rfl⟩ q; simp

/-- Left combination polynomial $A_{x,w}(X) = \sum_k z_k u_k(X)$ for `z = RankOneCS.fullVec x w`. -/
noncomputable def aPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) : Polynomial F :=
  ∑ k : Fin (1 + nPub + nWit), Polynomial.C (RankOneCS.fullVec x w k) * qap.uPoly k

/-- Right combination polynomial $B_{x,w}(X) = \sum_k z_k v_k(X)$ for
`z = RankOneCS.fullVec x w`. -/
noncomputable def bPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) : Polynomial F :=
  ∑ k : Fin (1 + nPub + nWit), Polynomial.C (RankOneCS.fullVec x w k) * qap.vPoly k

/-- Output combination polynomial $C_{x,w}(X) = \sum_k z_k w_k(X)$ for
`z = RankOneCS.fullVec x w`. -/
noncomputable def cPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) : Polynomial F :=
  ∑ k : Fin (1 + nPub + nWit), Polynomial.C (RankOneCS.fullVec x w k) * qap.wPoly k

/-- Target divisibility polynomial $P_{x,w}(X) = A_{x,w}(X) B_{x,w}(X) - C_{x,w}(X)$. -/
noncomputable def targetPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) : Polynomial F :=
  qap.aPoly x w * qap.bPoly x w - qap.cPoly x w

theorem aPoly_def (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) :
    qap.aPoly x w =
      ∑ k : Fin (1 + nPub + nWit), Polynomial.C (RankOneCS.fullVec x w k) * qap.uPoly k := by rfl

theorem bPoly_def (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) :
    qap.bPoly x w =
      ∑ k : Fin (1 + nPub + nWit), Polynomial.C (RankOneCS.fullVec x w k) * qap.vPoly k := by rfl

theorem cPoly_def (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) :
    qap.cPoly x w =
      ∑ k : Fin (1 + nPub + nWit), Polynomial.C (RankOneCS.fullVec x w k) * qap.wPoly k := by rfl

theorem targetPoly_def (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) :
    qap.targetPoly x w = qap.aPoly x w * qap.bPoly x w - qap.cPoly x w := by rfl

@[simp, grind =]
theorem eval_aPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) (τ : F) :
    (qap.aPoly x w).eval τ =
      ∑ k : Fin (1 + nPub + nWit), RankOneCS.fullVec x w k * (qap.uPoly k).eval τ := by
  simp [aPoly, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem eval_bPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) (τ : F) :
    (qap.bPoly x w).eval τ =
      ∑ k : Fin (1 + nPub + nWit), RankOneCS.fullVec x w k * (qap.vPoly k).eval τ := by
  simp [bPoly, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem eval_cPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) (τ : F) :
    (qap.cPoly x w).eval τ =
      ∑ k : Fin (1 + nPub + nWit), RankOneCS.fullVec x w k * (qap.wPoly k).eval τ := by
  simp [cPoly, Polynomial.eval_finsetSum]

@[simp, grind =]
theorem eval_targetPoly (qap : QuadraticArithProgram F m nPub nWit)
    (x : Fin nPub → F) (w : Fin nWit → F) (τ : F) :
    (qap.targetPoly x w).eval τ =
      (qap.aPoly x w).eval τ * (qap.bPoly x w).eval τ - (qap.cPoly x w).eval τ := by
  simp [targetPoly]

end

end QuadraticArithProgram

/-! ### Section 3: Lagrange Interpolation Compilation and R1CS--QAP Equivalence -/

namespace RankOneCS

section
variable {F : Type u} [Field F] {m nPub nWit : ℕ}

/-- Compiles a rank-1 constraint system `cs` over a field `F` together with `m` distinct evaluation
points `pts : Fin m ↪ F` into a `QuadraticArithProgram` via columnwise Lagrange interpolation. -/
noncomputable def toQAP (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F) :
    QuadraticArithProgram F m nPub nWit where
  pts := pts
  uPoly k := Lagrange.interpolate Finset.univ pts (fun q ↦ cs.matU q k)
  vPoly k := Lagrange.interpolate Finset.univ pts (fun q ↦ cs.matV q k)
  wPoly k := Lagrange.interpolate Finset.univ pts (fun q ↦ cs.matW q k)

@[simp, grind =]
theorem toQAP_pts (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F) :
    (cs.toQAP pts).pts = pts := by rfl

theorem toQAP_uPoly_def (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) :
    (cs.toQAP pts).uPoly k = Lagrange.interpolate Finset.univ pts (fun q ↦ cs.matU q k) := by rfl

theorem toQAP_vPoly_def (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) :
    (cs.toQAP pts).vPoly k = Lagrange.interpolate Finset.univ pts (fun q ↦ cs.matV q k) := by rfl

theorem toQAP_wPoly_def (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) :
    (cs.toQAP pts).wPoly k = Lagrange.interpolate Finset.univ pts (fun q ↦ cs.matW q k) := by rfl

/-- Evaluating `(cs.toQAP pts).uPoly k` at node `pts q` recovers entry `cs.matU q k`. -/
@[simp, grind =]
theorem eval_toQAP_uPoly_pts (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) (q : Fin m) :
    ((cs.toQAP pts).uPoly k).eval (pts q) = cs.matU q k :=
  Lagrange.eval_interpolate_at_node _ pts.injective.injOn (Finset.mem_univ q)

/-- Evaluating `(cs.toQAP pts).vPoly k` at node `pts q` recovers entry `cs.matV q k`. -/
@[simp, grind =]
theorem eval_toQAP_vPoly_pts (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) (q : Fin m) :
    ((cs.toQAP pts).vPoly k).eval (pts q) = cs.matV q k :=
  Lagrange.eval_interpolate_at_node _ pts.injective.injOn (Finset.mem_univ q)

/-- Evaluating `(cs.toQAP pts).wPoly k` at node `pts q` recovers entry `cs.matW q k`. -/
@[simp, grind =]
theorem eval_toQAP_wPoly_pts (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) (q : Fin m) :
    ((cs.toQAP pts).wPoly k).eval (pts q) = cs.matW q k :=
  Lagrange.eval_interpolate_at_node _ pts.injective.injOn (Finset.mem_univ q)

/-- Each left wire polynomial of `cs.toQAP pts` has `degree` strictly less than `m`. -/
theorem degree_toQAP_uPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) : ((cs.toQAP pts).uPoly k).degree < m := by
  rw [toQAP_uPoly_def]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := Finset.univ) (fun q ↦ cs.matU q k) pts.injective.injOn

/-- Each right wire polynomial of `cs.toQAP pts` has `degree` strictly less than `m`. -/
theorem degree_toQAP_vPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) : ((cs.toQAP pts).vPoly k).degree < m := by
  rw [toQAP_vPoly_def]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := Finset.univ) (fun q ↦ cs.matV q k) pts.injective.injOn

/-- Each output wire polynomial of `cs.toQAP pts` has `degree` strictly less than `m`. -/
theorem degree_toQAP_wPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (k : Fin (1 + nPub + nWit)) : ((cs.toQAP pts).wPoly k).degree < m := by
  rw [toQAP_wPoly_def]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Lagrange.degree_interpolate_lt (s := Finset.univ) (fun q ↦ cs.matW q k) pts.injective.injOn

/-- When `0 < m`, each left wire polynomial of `cs.toQAP pts` has `natDegree < m`. -/
theorem natDegree_toQAP_uPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (hm : 0 < m) (k : Fin (1 + nPub + nWit)) : ((cs.toQAP pts).uPoly k).natDegree < m := by
  by_cases hp : (cs.toQAP pts).uPoly k = 0
  · simpa [hp] using hm
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (cs.degree_toQAP_uPoly_lt pts k)

/-- When `0 < m`, each right wire polynomial of `cs.toQAP pts` has `natDegree < m`. -/
theorem natDegree_toQAP_vPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (hm : 0 < m) (k : Fin (1 + nPub + nWit)) : ((cs.toQAP pts).vPoly k).natDegree < m := by
  by_cases hp : (cs.toQAP pts).vPoly k = 0
  · simpa [hp] using hm
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (cs.degree_toQAP_vPoly_lt pts k)

/-- When `0 < m`, each output wire polynomial of `cs.toQAP pts` has `natDegree < m`. -/
theorem natDegree_toQAP_wPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (hm : 0 < m) (k : Fin (1 + nPub + nWit)) : ((cs.toQAP pts).wPoly k).natDegree < m := by
  by_cases hp : (cs.toQAP pts).wPoly k = 0
  · simpa [hp] using hm
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (cs.degree_toQAP_wPoly_lt pts k)

private lemma degree_sum_C_mul_le {ι : Type*} (s : Finset ι) (c : ι → F)
    (p : ι → Polynomial F) (d : ℕ) (hp : ∀ k ∈ s, (p k).degree ≤ d) :
    (∑ k ∈ s, Polynomial.C (c k) * p k).degree ≤ d := by
  refine (Polynomial.degree_sum_le s _).trans (Finset.sup_le fun k hk ↦ ?_)
  by_cases hc : c k = 0
  · simp [hc]
  · rw [Polynomial.degree_C_mul hc]; exact hp k hk

/-- For `0 < m`, the target polynomial `(cs.toQAP pts).targetPoly x w` has `degree < 2 * m - 1`. -/
theorem degree_toQAP_targetPoly_lt (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (hm : 0 < m) (x : Fin nPub → F) (w : Fin nWit → F) :
    ((cs.toQAP pts).targetPoly x w).degree < (2 * m - 1 : ℕ) := by
  have hu : ∀ k ∈ (Finset.univ : Finset (Fin (1 + nPub + nWit))),
      ((cs.toQAP pts).uPoly k).degree ≤ (m - 1 : ℕ) := fun k _ ↦ by
    rw [toQAP_uPoly_def]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_le (s := Finset.univ) (fun q ↦ cs.matU q k) pts.injective.injOn
  have hv : ∀ k ∈ (Finset.univ : Finset (Fin (1 + nPub + nWit))),
      ((cs.toQAP pts).vPoly k).degree ≤ (m - 1 : ℕ) := fun k _ ↦ by
    rw [toQAP_vPoly_def]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_le (s := Finset.univ) (fun q ↦ cs.matV q k) pts.injective.injOn
  have hw : ∀ k ∈ (Finset.univ : Finset (Fin (1 + nPub + nWit))),
      ((cs.toQAP pts).wPoly k).degree ≤ (m - 1 : ℕ) := fun k _ ↦ by
    rw [toQAP_wPoly_def]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_le (s := Finset.univ) (fun q ↦ cs.matW q k) pts.injective.injOn
  have ha : ((cs.toQAP pts).aPoly x w).degree ≤ (m - 1 : ℕ) :=
    degree_sum_C_mul_le Finset.univ _ _ (m - 1) hu
  have hb : ((cs.toQAP pts).bPoly x w).degree ≤ (m - 1 : ℕ) :=
    degree_sum_C_mul_le Finset.univ _ _ (m - 1) hv
  have hc : ((cs.toQAP pts).cPoly x w).degree ≤ (m - 1 : ℕ) :=
    degree_sum_C_mul_le Finset.univ _ _ (m - 1) hw
  have hbound : m - 1 + (m - 1) < 2 * m - 1 := by omega
  have hab : ((cs.toQAP pts).aPoly x w * (cs.toQAP pts).bPoly x w).degree < (2 * m - 1 : ℕ) := by
    calc
      ((cs.toQAP pts).aPoly x w * (cs.toQAP pts).bPoly x w).degree
          ≤ ((cs.toQAP pts).aPoly x w).degree + ((cs.toQAP pts).bPoly x w).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ (m - 1 : ℕ) + (m - 1 : ℕ) := add_le_add ha hb
      _ = ((m - 1 + (m - 1) : ℕ) : WithBot ℕ) := by norm_cast
      _ < ((2 * m - 1 : ℕ) : WithBot ℕ) := by exact_mod_cast hbound
  have hc_lt : ((cs.toQAP pts).cPoly x w).degree < (2 * m - 1 : ℕ) :=
    hc.trans_lt (by exact_mod_cast (show m - 1 < 2 * m - 1 by omega))
  rw [QuadraticArithProgram.targetPoly_def]
  exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hab hc_lt)

/-- Fundamental $\mathrm{R1CS}$--$\mathrm{QAP}$ divisibility equivalence: `(x, w)` satisfies `cs`
if and only if the vanishing polynomial divides `(cs.toQAP pts).targetPoly x w`. -/
theorem satisfies_iff_vanishingPoly_dvd (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (x : Fin nPub → F) (w : Fin nWit → F) :
    cs.Satisfies x w ↔ (cs.toQAP pts).vanishingPoly ∣ (cs.toQAP pts).targetPoly x w := by
  rw [(cs.toQAP pts).vanishingPoly_dvd_iff_forall_eval_eq_zero, satisfies_iff]
  refine forall_congr' fun q ↦ ?_
  simp only [toQAP_pts, QuadraticArithProgram.eval_targetPoly, QuadraticArithProgram.eval_aPoly,
    QuadraticArithProgram.eval_bPoly, QuadraticArithProgram.eval_cPoly, eval_toQAP_uPoly_pts,
    eval_toQAP_vPoly_pts, eval_toQAP_wPoly_pts, Matrix.mulVec, dotProduct, sub_eq_zero]
  simp only [mul_comm (fullVec x w _)]

/-- Fundamental $\mathrm{R1CS}$--$\mathrm{QAP}$ degree-bounded quotient equivalence: `(x, w)`
satisfies `cs` if and only if `(cs.toQAP pts).targetPoly x w = h * (cs.toQAP pts).vanishingPoly`
for a quotient polynomial `h : Polynomial F` whose support indices satisfy `i + 1 < m` (so `h = 0`
when `m ≤ 1` and `deg h ≤ m - 2` when `m ≥ 2`). -/
theorem satisfies_iff_exists_quotient (cs : RankOneCS F m nPub nWit) (pts : Fin m ↪ F)
    (x : Fin nPub → F) (w : Fin nWit → F) :
    cs.Satisfies x w ↔
      ∃ h : Polynomial F,
        (∀ i ∈ h.support, i + 1 < m) ∧
          (cs.toQAP pts).targetPoly x w = h * (cs.toQAP pts).vanishingPoly := by
  rw [cs.satisfies_iff_vanishingPoly_dvd pts x w]
  constructor
  · rintro ⟨h, hh⟩
    by_cases hzero : h = 0
    · exact ⟨0, by simp, by simp [hh, hzero]⟩
    · refine ⟨h, ?_, by rw [hh, mul_comm]⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exfalso
        have hvan0 : (cs.toQAP pts).vanishingPoly = 1 := by
          simp [QuadraticArithProgram.vanishingPoly_def]
        have htarg0 : (cs.toQAP pts).targetPoly x w = 0 := by
          simp [QuadraticArithProgram.targetPoly_def, QuadraticArithProgram.aPoly_def,
            QuadraticArithProgram.bPoly_def, QuadraticArithProgram.cPoly_def, toQAP_uPoly_def,
            toQAP_vPoly_def, toQAP_wPoly_def, Finset.univ_eq_empty]
        rw [htarg0, hvan0, one_mul] at hh
        exact hzero hh.symm
      · intro i hi
        have hi_le : i ≤ h.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
        have hdeg_eq :
            ((cs.toQAP pts).targetPoly x w).degree = ((m + h.natDegree : ℕ) : WithBot ℕ) := by
          rw [hh, Polynomial.degree_mul, (cs.toQAP pts).degree_vanishingPoly,
            Polynomial.degree_eq_natDegree hzero]
          norm_cast
        have hdeg_lt := cs.degree_toQAP_targetPoly_lt pts hm x w
        rw [hdeg_eq] at hdeg_lt
        have hnat_lt : m + h.natDegree < 2 * m - 1 := by exact_mod_cast hdeg_lt
        omega
  · rintro ⟨h, _, hh⟩
    exact ⟨h, by rw [hh, mul_comm]⟩

end

end RankOneCS

/-! ### Section 4: Concrete Finite-Field Non-Vacuity Instance over `ZMod 5` -/

/-- Concrete two-constraint $\mathrm{R1CS}$ over `ZMod 5` with `1` public input and `2` private
witness wires encoding the nonzero quadratic-residue system `w 0 * w 0 = x 0` and
`w 0 * w 1 = 1`. -/
def nonZeroQuadResCS : RankOneCS (ZMod 5) 2 1 2 where
  matU := Matrix.of fun _ k ↦ if k = RankOneCS.witIdx 0 then 1 else 0
  matV := Matrix.of fun q k ↦
    if q = 0 then (if k = RankOneCS.witIdx 0 then 1 else 0)
    else (if k = RankOneCS.witIdx 1 then 1 else 0)
  matW := Matrix.of fun q k ↦
    if q = 0 then (if k = RankOneCS.pubIdx 0 then 1 else 0)
    else (if k = 0 then 1 else 0)

private lemma nonZeroQuadResCS_satisfies_iff (x : Fin 1 → ZMod 5) (w : Fin 2 → ZMod 5) :
    nonZeroQuadResCS.Satisfies x w ↔ w 0 * w 0 = x 0 ∧ w 0 * w 1 = 1 := by
  simp [RankOneCS.satisfies_iff, Fin.forall_fin_two, nonZeroQuadResCS, Matrix.mulVec, dotProduct]

/-- Public input `x 0 = 4` is satisfied in `nonZeroQuadResCS` by witness `(w 0, w 1) = (2, 3)`
since `2 * 2 = 4` and `2 * 3 = 1` in `ZMod 5`. -/
theorem nonZeroQuadResCS_satisfies_four :
    nonZeroQuadResCS.Satisfies (fun _ ↦ 4) (fun j ↦ if j = 0 then 2 else 3) := by
  rw [nonZeroQuadResCS_satisfies_iff]
  decide

/-- Public input `x 0 = 4` belongs to `nonZeroQuadResCS.language`. -/
theorem four_mem_nonZeroQuadResCS_language :
    (fun _ ↦ (4 : ZMod 5)) ∈ nonZeroQuadResCS.language :=
  RankOneCS.mem_language.mpr ⟨fun j ↦ if j = 0 then 2 else 3, nonZeroQuadResCS_satisfies_four⟩

/-- Public input `x 0 = 2` is a quadratic non-residue modulo `5` and admits no satisfying witness
in `nonZeroQuadResCS`. -/
theorem not_satisfies_nonZeroQuadResCS_two :
    ¬ ∃ w : Fin 2 → ZMod 5, nonZeroQuadResCS.Satisfies (fun _ ↦ 2) w := by
  rintro ⟨w, hw⟩
  rw [nonZeroQuadResCS_satisfies_iff] at hw
  exact (by decide : ∀ a : ZMod 5, a * a ≠ 2) (w 0) hw.1

/-- Public input `x 0 = 0` violates the invertibility constraint `w 0 * w 1 = 1` and admits no
satisfying witness in `nonZeroQuadResCS`. -/
theorem not_satisfies_nonZeroQuadResCS_zero :
    ¬ ∃ w : Fin 2 → ZMod 5, nonZeroQuadResCS.Satisfies (fun _ ↦ 0) w := by
  rintro ⟨w, hw⟩
  rw [nonZeroQuadResCS_satisfies_iff] at hw
  exact (by decide : ∀ a b : ZMod 5, a * a = 0 → a * b ≠ 1) (w 0) (w 1) hw.1 hw.2

/-- Public input `x 0 = 2` does not belong to `nonZeroQuadResCS.language`. -/
theorem two_notMem_nonZeroQuadResCS_language :
    (fun _ ↦ (2 : ZMod 5)) ∉ nonZeroQuadResCS.language := by
  rw [RankOneCS.mem_language]
  exact not_satisfies_nonZeroQuadResCS_two

end Computability

end
