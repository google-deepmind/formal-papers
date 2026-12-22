module

public import PaperLib.Combinatorics.Grid.InfinitePath
public import PaperLib.Combinatorics.Grid.TriangularLattice

/-!
# Hexagonal Boundary Cycles and Sphere Cardinalities in the Triangular Lattice

This module constructs for every radius $r \ge 1$ the explicit $6r$-periodic boundary
parametrization `Combinatorics.Grid.triangularHexagonVertex` of the hexagonal sphere
$S^{\mathrm{tri}}_r(0)$ in `SimpleGraph.triangularLatticeGraph`, its explicit inverse index map
`Combinatorics.Grid.triangularHexagonIndex`, the canonical bijection
`Combinatorics.Grid.triangularHexagonEquiv` between `Fin (6 * r)` and $S^{\mathrm{tri}}_r(0)$, and
the closed boundary walk `Combinatorics.Grid.triangularHexagonCycle` of length $6r$ starting at
$(r, 0)$. We prove that `Combinatorics.Grid.triangularHexagonCycle` is a simple cycle whose vertex
support is $S^{\mathrm{tri}}_r(0)$, and deduce the exact cardinality formulas
$|S^{\mathrm{tri}}_r(c)| = 6r$ (for $r \ge 1$) and $|B^{\mathrm{tri}}_r(c)| = 1 + 3r(r + 1)$ (for
all $r \in \mathbb{N}$).

## Main declarations

- `Combinatorics.Grid.triangularHexagonVertex`, `Combinatorics.Grid.triangularHexagonIndex`:
  explicit $6r$-periodic counterclockwise boundary parametrization of $S^{\mathrm{tri}}_r(0)$ and
  its explicit inverse index map.
- `Combinatorics.Grid.bijOn_triangularHexagonVertex`,
  `Combinatorics.Grid.triangularHexagonEquiv`: set-level `Set.BijOn` bijection from
  $\{k \in \mathbb{N} \mid k < 6r\}$ onto $S^{\mathrm{tri}}_r(0)$ and canonical equivalence
  `Fin (6 * r) ≃ {p : ℤ × ℤ // p ∈ triangularSphere 0 r}` for $r \ge 1$.
- `Combinatorics.Grid.triangularHexagonCycle`,
  `Combinatorics.Grid.isCycle_triangularHexagonCycle`,
  `Combinatorics.Grid.mem_support_triangularHexagonCycle`,
  `Combinatorics.Grid.support_triangularHexagonCycle_toFinset_eq_triangularSphere`: the closed walk
  of length $6r$ traversing $S^{\mathrm{tri}}_r(0)$ as a simple cycle.
- `Combinatorics.Grid.card_triangularSphere`, `Combinatorics.Grid.card_triangularBall`: exact
  vertex counts $6r$ ($r \ge 1$) for hexagonal spheres and $1 + 3r(r + 1)$ for closed hexagonal
  balls.
-/

@[expose] public section

section TriangularHexagonParametrization

open SimpleGraph

namespace Combinatorics.Grid

private def triangularHexagonSide (R : ℤ) (side : ℕ) (t : ℤ) : ℤ × ℤ :=
  if side = 0 then (R, t)
  else if side = 1 then (R - t, R)
  else if side = 2 then (-t, R - t)
  else if side = 3 then (-R, -t)
  else if side = 4 then (-R + t, -R)
  else (t, -R + t)

private lemma triangularHexagonSide_def (R : ℤ) (side : ℕ) (t : ℤ) :
    triangularHexagonSide R side t =
      if side = 0 then (R, t)
      else if side = 1 then (R - t, R)
      else if side = 2 then (-t, R - t)
      else if side = 3 then (-R, -t)
      else if side = 4 then (-R + t, -R)
      else (t, -R + t) := rfl

private lemma triangularHexagonSide_zero (R t : ℤ) :
    triangularHexagonSide R 0 t = (R, t) := rfl

private lemma triangularNorm_triangularHexagonSide {r : ℕ} (side : ℕ) {t : ℕ} (ht : t < r) :
    triangularNorm (triangularHexagonSide (r : ℤ) side (t : ℤ)) = r := by
  rw [triangularHexagonSide_def]
  split_ifs <;> simp only [triangularNorm_mk] <;> omega

private lemma triangularDist_triangularHexagonSide_step (r side t : ℕ) :
    triangularDist (triangularHexagonSide (r : ℤ) side (t : ℤ))
      (triangularHexagonSide (r : ℤ) side ((t + 1 : ℕ) : ℤ)) = 1 := by
  simp only [triangularHexagonSide_def]
  split_ifs <;> simp only [triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk] <;> omega

private lemma triangularDist_triangularHexagonSide_corner {r side : ℕ} (hr : 1 ≤ r)
    (hs : side < 5) :
    triangularDist (triangularHexagonSide (r : ℤ) side ((r - 1 : ℕ) : ℤ))
      (triangularHexagonSide (r : ℤ) (side + 1) 0) = 1 := by
  rcases (by omega : side = 0 ∨ side = 1 ∨ side = 2 ∨ side = 3 ∨ side = 4) with
    rfl | rfl | rfl | rfl | rfl <;>
    { simp only [triangularHexagonSide_def, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte,
        triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
      omega }

private lemma triangularHexagonSide_inj {r s₁ t₁ s₂ t₂ : ℕ}
    (hs₁ : s₁ < 6) (ht₁ : t₁ < r) (hs₂ : s₂ < 6) (ht₂ : t₂ < r)
    (hEq : triangularHexagonSide (r : ℤ) s₁ (t₁ : ℤ) =
      triangularHexagonSide (r : ℤ) s₂ (t₂ : ℤ)) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  rcases (by omega : s₁ = 0 ∨ s₁ = 1 ∨ s₁ = 2 ∨ s₁ = 3 ∨ s₁ = 4 ∨ s₁ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : s₂ = 0 ∨ s₂ = 1 ∨ s₂ = 2 ∨ s₂ = 3 ∨ s₂ = 4 ∨ s₂ = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    { simp only [triangularHexagonSide_def, Nat.reduceEqDiff, ↓reduceIte,
        Prod.mk.injEq] at hEq
      omega }

/-- Explicit $6r$-periodic vertex parametrization of the hexagonal sphere $S^{\mathrm{tri}}_r(0)$
for radius $r \ge 1$ (totalized to $(0, 0)$ at $r = 0$), traversing its $6$ sides counterclockwise
for $k \in \{0, \dots, 6r - 1\}$ (reduced modulo $6r$):
- Side $0$ ($0 \le t < r$): $(r, t)$,
- Side $1$ ($0 \le t < r$): $(r - t, r)$,
- Side $2$ ($0 \le t < r$): $(-t, r - t)$,
- Side $3$ ($0 \le t < r$): $(-r, -t)$,
- Side $4$ ($0 \le t < r$): $(-r + t, -r)$,
- Side $5$ ($0 \le t < r$): $(t, -r + t)$. -/
def triangularHexagonVertex (r : ℕ) (k : ℕ) : ℤ × ℤ :=
  if r = 0 then (0, 0)
  else
    let m := k % (6 * r)
    let s := m / r
    let t : ℤ := (m % r : ℕ)
    if s = 0 then ((r : ℤ), t)
    else if s = 1 then ((r : ℤ) - t, (r : ℤ))
    else if s = 2 then (-t, (r : ℤ) - t)
    else if s = 3 then (-(r : ℤ), -t)
    else if s = 4 then (-(r : ℤ) + t, -(r : ℤ))
    else (t, -(r : ℤ) + t)

/-- Definitional unfolding of `Combinatorics.Grid.triangularHexagonVertex`. -/
lemma triangularHexagonVertex_def (r k : ℕ) :
    triangularHexagonVertex r k =
      if r = 0 then (0, 0)
      else
        let m := k % (6 * r)
        let s := m / r
        let t : ℤ := (m % r : ℕ)
        if s = 0 then ((r : ℤ), t)
        else if s = 1 then ((r : ℤ) - t, (r : ℤ))
        else if s = 2 then (-t, (r : ℤ) - t)
        else if s = 3 then (-(r : ℤ), -t)
        else if s = 4 then (-(r : ℤ) + t, -(r : ℤ))
        else (t, -(r : ℤ) + t) := rfl

private lemma triangularHexagonVertex_eq_side {r : ℕ} (hr : r ≠ 0) (k : ℕ) :
    triangularHexagonVertex r k =
      triangularHexagonSide (r : ℤ) ((k % (6 * r)) / r) (((k % (6 * r)) % r : ℕ) : ℤ) := by
  simp [triangularHexagonVertex_def, triangularHexagonSide_def, hr]

/-- At radius $r = 0$, `Combinatorics.Grid.triangularHexagonVertex` evaluates to $(0, 0)$ for
every index $k \in \mathbb{N}$. -/
@[simp, grind =]
lemma triangularHexagonVertex_zero_left (k : ℕ) :
    triangularHexagonVertex 0 k = (0, 0) := rfl

/-- The hexagonal boundary sequence starts at $\gamma_r(0) = (r, 0)$ for every
$r \in \mathbb{N}$. -/
@[simp, grind =]
lemma triangularHexagonVertex_zero_right (r : ℕ) :
    triangularHexagonVertex r 0 = ((r : ℤ), 0) := by
  by_cases hr : r = 0
  · subst hr; rfl
  · rw [triangularHexagonVertex_eq_side hr]
    simpa using triangularHexagonSide_zero (r : ℤ) 0

/-- Reducing the index modulo $6r$ does not change `Combinatorics.Grid.triangularHexagonVertex`. -/
@[simp, grind =]
lemma triangularHexagonVertex_mod (r k : ℕ) :
    triangularHexagonVertex r (k % (6 * r)) = triangularHexagonVertex r k := by
  by_cases hr : r = 0
  · subst hr; rfl
  · simp [triangularHexagonVertex_def, hr]

/-- `Combinatorics.Grid.triangularHexagonVertex` $r$ is periodic with period $6r$. -/
@[simp, grind =]
lemma triangularHexagonVertex_add_six_mul (r k : ℕ) :
    triangularHexagonVertex r (k + 6 * r) = triangularHexagonVertex r k := by
  by_cases hr : r = 0
  · subst hr; rfl
  · simp [triangularHexagonVertex_def, hr]

/-- The hexagonal boundary sequence satisfies $\gamma_r(6r) = \gamma_r(0)$ for all
$r \in \mathbb{N}$. -/
lemma triangularHexagonVertex_six_mul (r : ℕ) :
    triangularHexagonVertex r (6 * r) = triangularHexagonVertex r 0 := by
  simpa using triangularHexagonVertex_add_six_mul r 0

private lemma triangularHexagonVertex_of_lt {r s t : ℕ} (hs : s < 6) (ht : t < r) :
    triangularHexagonVertex r (r * s + t) = triangularHexagonSide (r : ℤ) s (t : ℤ) := by
  have hr0 : r ≠ 0 := by omega
  have hlt : r * s + t < 6 * r := by
    calc
      r * s + t ≤ r * 5 + t := Nat.add_le_add_right (Nat.mul_le_mul_left r (by omega)) t
      _ < 6 * r := by omega
  have hdiv : (r * s + t) / r = s := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_zero_iff.mpr (Or.inr ht), zero_add]
  have hmod : (r * s + t) % r = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  rw [triangularHexagonVertex_eq_side hr0]
  simp [Nat.mod_eq_of_lt hlt, hdiv, hmod]

/-- Explicit coordinate formula on side $0$ ($0 \le t < r$): $\gamma_r(t) = (r, t)$. -/
lemma triangularHexagonVertex_side_zero {r t : ℕ} (ht : t < r) :
    triangularHexagonVertex r t = ((r : ℤ), (t : ℤ)) := by
  simpa [triangularHexagonSide_zero] using triangularHexagonVertex_of_lt (by decide : 0 < 6) ht

/-- Explicit coordinate formula on side $1$ ($0 \le t < r$): $\gamma_r(r + t) = (r - t, r)$. -/
lemma triangularHexagonVertex_side_one {r t : ℕ} (ht : t < r) :
    triangularHexagonVertex r (r + t) = ((r : ℤ) - (t : ℤ), (r : ℤ)) := by
  simpa [triangularHexagonSide_def] using triangularHexagonVertex_of_lt (by decide : 1 < 6) ht

/-- Explicit coordinate formula on side $2$ ($0 \le t < r$):
$\gamma_r(2r + t) = (-t, r - t)$. -/
lemma triangularHexagonVertex_side_two {r t : ℕ} (ht : t < r) :
    triangularHexagonVertex r (2 * r + t) = (-(t : ℤ), (r : ℤ) - (t : ℤ)) := by
  simpa [Nat.mul_comm r 2, triangularHexagonSide_def] using
    triangularHexagonVertex_of_lt (by decide : 2 < 6) ht

/-- Explicit coordinate formula on side $3$ ($0 \le t < r$):
$\gamma_r(3r + t) = (-r, -t)$. -/
lemma triangularHexagonVertex_side_three {r t : ℕ} (ht : t < r) :
    triangularHexagonVertex r (3 * r + t) = (-(r : ℤ), -(t : ℤ)) := by
  simpa [Nat.mul_comm r 3, triangularHexagonSide_def] using
    triangularHexagonVertex_of_lt (by decide : 3 < 6) ht

/-- Explicit coordinate formula on side $4$ ($0 \le t < r$):
$\gamma_r(4r + t) = (-r + t, -r)$. -/
lemma triangularHexagonVertex_side_four {r t : ℕ} (ht : t < r) :
    triangularHexagonVertex r (4 * r + t) = (-(r : ℤ) + (t : ℤ), -(r : ℤ)) := by
  simpa [Nat.mul_comm r 4, triangularHexagonSide_def] using
    triangularHexagonVertex_of_lt (by decide : 4 < 6) ht

/-- Explicit coordinate formula on side $5$ ($0 \le t < r$):
$\gamma_r(5r + t) = (t, -r + t)$. -/
lemma triangularHexagonVertex_side_five {r t : ℕ} (ht : t < r) :
    triangularHexagonVertex r (5 * r + t) = ((t : ℤ), -(r : ℤ) + (t : ℤ)) := by
  simpa [Nat.mul_comm r 5, triangularHexagonSide_def] using
    triangularHexagonVertex_of_lt (by decide : 5 < 6) ht

/-- Every vertex $\gamma_r(k)$ lies on the hexagonal sphere $S^{\mathrm{tri}}_r(0)$ for all
$r, k \in \mathbb{N}$. -/
lemma triangularHexagonVertex_mem_triangularSphere (r k : ℕ) :
    triangularHexagonVertex r k ∈ triangularSphere 0 r := by
  rw [mem_triangularSphere, triangularDist_zero_left]
  by_cases hr0 : r = 0
  · subst hr0; simp
  · let m := k % (6 * r)
    have ht : m % r < r := Nat.mod_lt m (by omega)
    rw [triangularHexagonVertex_eq_side hr0]
    exact triangularNorm_triangularHexagonSide (m / r) ht

/-- For $r \ge 1$, consecutive vertices $\gamma_r(k)$ and $\gamma_r(k + 1)$ are adjacent in
`SimpleGraph.triangularLatticeGraph` for every $k \in \mathbb{N}$. -/
lemma triangularHexagonVertex_adj_succ {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    triangularLatticeGraph.Adj (triangularHexagonVertex r k)
      (triangularHexagonVertex r (k + 1)) := by
  have hr0 : r ≠ 0 := by omega
  let m := k % (6 * r)
  have hm_lt : m < 6 * r := Nat.mod_lt k (by omega)
  have hk_eq : triangularHexagonVertex r k = triangularHexagonVertex r m :=
    (triangularHexagonVertex_mod r k).symm
  have hk1_eq : triangularHexagonVertex r (k + 1) = triangularHexagonVertex r (m + 1) := by
    simp [triangularHexagonVertex_def, hr0, m, Nat.add_mod]
  rw [hk_eq, hk1_eq, triangularLatticeGraph_adj]
  let s := m / r
  let t := m % r
  have hs : s < 6 := Nat.div_lt_of_lt_mul (by omega)
  have ht : t < r := Nat.mod_lt m (by omega)
  have hm_decomp : r * s + t = m := Nat.div_add_mod m r
  rw [← hm_decomp, triangularHexagonVertex_of_lt hs ht]
  by_cases ht_end : t + 1 < r
  · have hstep : r * s + t + 1 = r * s + (t + 1) := by omega
    rw [hstep, triangularHexagonVertex_of_lt hs ht_end]
    exact triangularDist_triangularHexagonSide_step r s t
  · have ht_eq : t = r - 1 := by omega
    have ht1 : t + 1 = r := by omega
    by_cases hs5 : s < 5
    · have hstep : r * s + t + 1 = r * (s + 1) + 0 := by
        rw [Nat.add_assoc, ht1, ← Nat.mul_succ, Nat.add_zero]
      rw [hstep, triangularHexagonVertex_of_lt (by omega) (by omega), ht_eq]
      exact triangularDist_triangularHexagonSide_corner hr hs5
    · have hs_eq : s = 5 := by omega
      have hwrap : r * s + t + 1 = 6 * r := by rw [hs_eq]; omega
      rw [hwrap, triangularHexagonVertex_six_mul, triangularHexagonVertex_zero_right,
        hs_eq, ht_eq]
      simp only [triangularHexagonSide_def, Nat.reduceEqDiff, ↓reduceIte,
        triangularDist_def, Prod.mk_sub_mk, triangularNorm_mk]
      omega

/-- Injectivity of `Combinatorics.Grid.triangularHexagonVertex` $r$ on
$\{k \in \mathbb{N} \mid k < 6r\}$ for every $r \in \mathbb{N}$. -/
lemma injOn_triangularHexagonVertex (r : ℕ) :
    Set.InjOn (triangularHexagonVertex r) {k : ℕ | k < 6 * r} := by
  intro k₁ hk₁ k₂ hk₂ hEq
  rw [Set.mem_ofPred_eq] at hk₁ hk₂
  have hs₁ : k₁ / r < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hs₂ : k₂ / r < 6 := Nat.div_lt_of_lt_mul (by omega)
  have ht₁ : k₁ % r < r := Nat.mod_lt k₁ (by omega)
  have ht₂ : k₂ % r < r := Nat.mod_lt k₂ (by omega)
  have hd₁ : r * (k₁ / r) + k₁ % r = k₁ := Nat.div_add_mod k₁ r
  have hd₂ : r * (k₂ / r) + k₂ % r = k₂ := Nat.div_add_mod k₂ r
  rw [← hd₁, ← hd₂, triangularHexagonVertex_of_lt hs₁ ht₁,
    triangularHexagonVertex_of_lt hs₂ ht₂] at hEq
  obtain ⟨hsq, htq⟩ := triangularHexagonSide_inj hs₁ ht₁ hs₂ ht₂ hEq
  rw [← hd₁, ← hd₂, hsq, htq]

end Combinatorics.Grid

end TriangularHexagonParametrization

section TriangularHexagonBijection

namespace Combinatorics.Grid

/-- Explicit inverse index map for `Combinatorics.Grid.triangularHexagonVertex` on the hexagonal
sphere $S^{\mathrm{tri}}_r(0)$ for $r \ge 1$, assigning to $p = (x, y) \in \mathbb{Z} \times
\mathbb{Z}$ its counterclockwise index in $\{0, \dots, 6r - 1\}$ (and returning $0$ when
$r = 0$). -/
def triangularHexagonIndex (r : ℕ) (p : ℤ × ℤ) : ℕ :=
  if r = 0 then 0
  else if p.1 = (r : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (r : ℤ) then p.2.toNat
  else if p.2 = (r : ℤ) ∧ 0 < p.1 ∧ p.1 ≤ (r : ℤ) then r + ((r : ℤ) - p.1).toNat
  else if p.2 - p.1 = (r : ℤ) ∧ -(r : ℤ) < p.1 ∧ p.1 ≤ 0 then 2 * r + (-p.1).toNat
  else if p.1 = -(r : ℤ) ∧ -(r : ℤ) < p.2 ∧ p.2 ≤ 0 then 3 * r + (-p.2).toNat
  else if p.2 = -(r : ℤ) ∧ -(r : ℤ) ≤ p.1 ∧ p.1 < 0 then 4 * r + (p.1 + (r : ℤ)).toNat
  else 5 * r + p.1.toNat

/-- Definitional unfolding of `Combinatorics.Grid.triangularHexagonIndex`. -/
lemma triangularHexagonIndex_def (r : ℕ) (p : ℤ × ℤ) :
    triangularHexagonIndex r p =
      if r = 0 then 0
      else if p.1 = (r : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < (r : ℤ) then p.2.toNat
      else if p.2 = (r : ℤ) ∧ 0 < p.1 ∧ p.1 ≤ (r : ℤ) then r + ((r : ℤ) - p.1).toNat
      else if p.2 - p.1 = (r : ℤ) ∧ -(r : ℤ) < p.1 ∧ p.1 ≤ 0 then 2 * r + (-p.1).toNat
      else if p.1 = -(r : ℤ) ∧ -(r : ℤ) < p.2 ∧ p.2 ≤ 0 then 3 * r + (-p.2).toNat
      else if p.2 = -(r : ℤ) ∧ -(r : ℤ) ≤ p.1 ∧ p.1 < 0 then 4 * r + (p.1 + (r : ℤ)).toNat
      else 5 * r + p.1.toNat := rfl

/-- At radius $r = 0$, `Combinatorics.Grid.triangularHexagonIndex` returns $0$ for every lattice
point $p \in \mathbb{Z} \times \mathbb{Z}$. -/
@[simp, grind =]
lemma triangularHexagonIndex_zero_left (p : ℤ × ℤ) :
    triangularHexagonIndex 0 p = 0 := rfl

/-- For $r \ge 1$ and $p \in S^{\mathrm{tri}}_r(0)$, the boundary index
`Combinatorics.Grid.triangularHexagonIndex` $r\;p$ is strictly less than $6r$. -/
lemma triangularHexagonIndex_lt_six_mul {r : ℕ} (hr : 1 ≤ r) {p : ℤ × ℤ}
    (hp : p ∈ triangularSphere 0 r) :
    triangularHexagonIndex r p < 6 * r := by
  rcases p with ⟨x, y⟩
  rw [mem_triangularSphere, triangularDist_zero_left, triangularNorm_mk] at hp
  have hr0 : r ≠ 0 := by omega
  rw [triangularHexagonIndex_def]
  simp only [hr0, ↓reduceIte]
  split_ifs <;> omega

/-- Right-inverse identity: for $r \ge 1$ and $p \in S^{\mathrm{tri}}_r(0)$,
`Combinatorics.Grid.triangularHexagonVertex` composed with
`Combinatorics.Grid.triangularHexagonIndex` recovers $p$. -/
lemma triangularHexagonVertex_triangularHexagonIndex {r : ℕ} (hr : 1 ≤ r) {p : ℤ × ℤ}
    (hp : p ∈ triangularSphere 0 r) :
    triangularHexagonVertex r (triangularHexagonIndex r p) = p := by
  rcases p with ⟨x, y⟩
  rw [mem_triangularSphere, triangularDist_zero_left, triangularNorm_mk] at hp
  have hr0 : r ≠ 0 := by omega
  rw [triangularHexagonIndex_def]
  simp only [hr0, ↓reduceIte]
  split_ifs with h0 h1 h2 h3 h4
  · rw [triangularHexagonVertex_side_zero (by omega), Prod.mk.injEq]; omega
  · rw [triangularHexagonVertex_side_one (by omega), Prod.mk.injEq]; omega
  · rw [triangularHexagonVertex_side_two (by omega), Prod.mk.injEq]; omega
  · rw [triangularHexagonVertex_side_three (by omega), Prod.mk.injEq]; omega
  · rw [triangularHexagonVertex_side_four (by omega), Prod.mk.injEq]; omega
  · rw [triangularHexagonVertex_side_five (by omega), Prod.mk.injEq]; omega

/-- Left-inverse identity: for $k < 6r$, `Combinatorics.Grid.triangularHexagonIndex` composed
with `Combinatorics.Grid.triangularHexagonVertex` recovers $k$. -/
lemma triangularHexagonIndex_triangularHexagonVertex {r k : ℕ} (hk : k < 6 * r) :
    triangularHexagonIndex r (triangularHexagonVertex r k) = k := by
  have hr : 1 ≤ r := by omega
  have hp := triangularHexagonVertex_mem_triangularSphere r k
  exact injOn_triangularHexagonVertex r
    (triangularHexagonIndex_lt_six_mul hr hp) hk
    (triangularHexagonVertex_triangularHexagonIndex hr hp)

/-- Surjectivity of `Combinatorics.Grid.triangularHexagonVertex` onto the hexagonal sphere
$S^{\mathrm{tri}}_r(0)$ for $r \ge 1$. -/
lemma exists_lt_triangularHexagonVertex_eq {r : ℕ} (hr : 1 ≤ r) {p : ℤ × ℤ}
    (hp : p ∈ triangularSphere 0 r) :
    ∃ k < 6 * r, triangularHexagonVertex r k = p :=
  ⟨triangularHexagonIndex r p, triangularHexagonIndex_lt_six_mul hr hp,
    triangularHexagonVertex_triangularHexagonIndex hr hp⟩

/-- For $r \ge 1$, `Combinatorics.Grid.triangularHexagonVertex` $r$ restricts to a bijection from
$\{k \in \mathbb{N} \mid k < 6r\}$ onto the hexagonal sphere $S^{\mathrm{tri}}_r(0)$. -/
theorem bijOn_triangularHexagonVertex {r : ℕ} (hr : 1 ≤ r) :
    Set.BijOn (triangularHexagonVertex r) {k : ℕ | k < 6 * r}
      (triangularSphere 0 r : Set (ℤ × ℤ)) := by
  refine ⟨fun k _ ↦ triangularHexagonVertex_mem_triangularSphere r k,
    injOn_triangularHexagonVertex r, fun p hp ↦ ?_⟩
  obtain ⟨k, hk, hEq⟩ := exists_lt_triangularHexagonVertex_eq hr hp
  exact ⟨k, hk, hEq⟩

/-- Canonical bijection from `Fin (6 * r)` onto the hexagonal sphere $S^{\mathrm{tri}}_r(0)$ for
$r \ge 1$, sending $k$ to `Combinatorics.Grid.triangularHexagonVertex` $r\;k$. -/
def triangularHexagonEquiv {r : ℕ} (hr : 1 ≤ r) :
    Fin (6 * r) ≃ {p : ℤ × ℤ // p ∈ triangularSphere 0 r} where
  toFun k := ⟨triangularHexagonVertex r k.val,
    triangularHexagonVertex_mem_triangularSphere r k.val⟩
  invFun p := ⟨triangularHexagonIndex r p.val,
    triangularHexagonIndex_lt_six_mul hr p.property⟩
  left_inv k := Fin.ext (triangularHexagonIndex_triangularHexagonVertex k.isLt)
  right_inv p := Subtype.ext (triangularHexagonVertex_triangularHexagonIndex hr p.property)

/-- Definitional unfolding of `Combinatorics.Grid.triangularHexagonEquiv`. -/
lemma triangularHexagonEquiv_def {r : ℕ} (hr : 1 ≤ r) (k : Fin (6 * r)) :
    triangularHexagonEquiv hr k =
      ⟨triangularHexagonVertex r k.val,
        triangularHexagonVertex_mem_triangularSphere r k.val⟩ := rfl

/-- Evaluating `Combinatorics.Grid.triangularHexagonEquiv` at $k \in \mathrm{Fin}\,(6r)$ yields
`Combinatorics.Grid.triangularHexagonVertex` $r\;k$. -/
@[simp, grind =]
lemma triangularHexagonEquiv_apply_coe {r : ℕ} (hr : 1 ≤ r) (k : Fin (6 * r)) :
    ((triangularHexagonEquiv hr k) : ℤ × ℤ) = triangularHexagonVertex r k.val := rfl

/-- Evaluating `(Combinatorics.Grid.triangularHexagonEquiv hr).symm` at $p \in
S^{\mathrm{tri}}_r(0)$ yields `Combinatorics.Grid.triangularHexagonIndex` $r\;p$. -/
@[simp, grind =]
lemma triangularHexagonEquiv_symm_apply_val {r : ℕ} (hr : 1 ≤ r)
    (p : {p : ℤ × ℤ // p ∈ triangularSphere 0 r}) :
    ((triangularHexagonEquiv hr).symm p).val = triangularHexagonIndex r p.val := rfl

end Combinatorics.Grid

end TriangularHexagonBijection

section TriangularHexagonBoundaryCycle

open SimpleGraph

namespace Combinatorics.Grid

/-- The closed walk of length $6r$ around the hexagonal sphere $S^{\mathrm{tri}}_r(0)$ starting
and ending at $(r, 0)$ for $r \ge 1$. -/
def triangularHexagonCycle {r : ℕ} (hr : 1 ≤ r) :
    triangularLatticeGraph.Walk ((r : ℤ), 0) ((r : ℤ), 0) :=
  (Walk.ofChain (triangularHexagonVertex r) (triangularHexagonVertex_adj_succ hr) 0 (6 * r)).copy
    (triangularHexagonVertex_zero_right r)
    ((congrArg (triangularHexagonVertex r) (zero_add (6 * r))).trans
      ((triangularHexagonVertex_six_mul r).trans (triangularHexagonVertex_zero_right r)))

/-- Definitional unfolding of `Combinatorics.Grid.triangularHexagonCycle`. -/
lemma triangularHexagonCycle_def {r : ℕ} (hr : 1 ≤ r) :
    triangularHexagonCycle hr =
      (Walk.ofChain (triangularHexagonVertex r)
        (triangularHexagonVertex_adj_succ hr) 0 (6 * r)).copy
        (triangularHexagonVertex_zero_right r)
        ((congrArg (triangularHexagonVertex r) (zero_add (6 * r))).trans
          ((triangularHexagonVertex_six_mul r).trans
            (triangularHexagonVertex_zero_right r))) := rfl

/-- The hexagonal boundary walk `Combinatorics.Grid.triangularHexagonCycle` $hr$ has length
$6r$. -/
@[simp, grind =]
lemma length_triangularHexagonCycle {r : ℕ} (hr : 1 ≤ r) :
    (triangularHexagonCycle hr).length = 6 * r := by
  simp [triangularHexagonCycle_def]

/-- A lattice point $p \in \mathbb{Z} \times \mathbb{Z}$ lies in the vertex support of
`Combinatorics.Grid.triangularHexagonCycle` $hr$ if and only if $p$ belongs to the hexagonal
sphere $S^{\mathrm{tri}}_r(0)$. -/
@[simp, grind =]
theorem mem_support_triangularHexagonCycle {r : ℕ} (hr : 1 ≤ r) {p : ℤ × ℤ} :
    p ∈ (triangularHexagonCycle hr).support ↔ p ∈ triangularSphere 0 r := by
  rw [triangularHexagonCycle_def, Walk.support_copy, Walk.mem_support_ofChain_iff]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact triangularHexagonVertex_mem_triangularSphere r (0 + k)
  · intro hp
    obtain ⟨k, hk, rfl⟩ := exists_lt_triangularHexagonVertex_eq hr hp
    exact ⟨k, by omega, by simp⟩

/-- **Hexagonal Boundary Cycle Theorem**: for every radius $r \ge 1$,
`Combinatorics.Grid.triangularHexagonCycle` $hr$ is a simple cycle (`SimpleGraph.Walk.IsCycle`) of
length $6r$ in `SimpleGraph.triangularLatticeGraph` whose vertex set is the hexagonal sphere
$S^{\mathrm{tri}}_r(0)$. -/
theorem isCycle_triangularHexagonCycle {r : ℕ} (hr : 1 ≤ r) :
    (triangularHexagonCycle hr).IsCycle := by
  have hadj := triangularHexagonVertex_adj_succ hr
  let m : ℕ := 6 * r - 1
  have hm : m + 1 = 6 * r := by omega
  let tailWalk : triangularLatticeGraph.Walk
      (triangularHexagonVertex r 1) (triangularHexagonVertex r 0) :=
    (Walk.ofChain (triangularHexagonVertex r) hadj 1 m).copy rfl
      (by rw [show 1 + m = 6 * r by omega, triangularHexagonVertex_six_mul])
  have hpath : tailWalk.IsPath := by
    dsimp only [tailWalk]
    rw [Walk.isPath_copy]
    refine Walk.isPath_ofChain (triangularHexagonVertex r) hadj 1 m fun i hi j hj hEq ↦ ?_
    by_cases hi_m : i = m <;> by_cases hj_m : j = m
    · omega
    · exfalso
      subst hi_m
      rw [show 1 + m = 6 * r by omega, triangularHexagonVertex_six_mul] at hEq
      have h0 := injOn_triangularHexagonVertex r
        (show 0 ∈ {k : ℕ | k < 6 * r} by rw [Set.mem_ofPred_eq]; omega)
        (show 1 + j ∈ {k : ℕ | k < 6 * r} by rw [Set.mem_ofPred_eq]; omega) hEq
      omega
    · exfalso
      subst hj_m
      rw [show 1 + m = 6 * r by omega, triangularHexagonVertex_six_mul] at hEq
      have h0 := injOn_triangularHexagonVertex r
        (show 1 + i ∈ {k : ℕ | k < 6 * r} by rw [Set.mem_ofPred_eq]; omega)
        (show 0 ∈ {k : ℕ | k < 6 * r} by rw [Set.mem_ofPred_eq]; omega) hEq
      omega
    · have h1 := injOn_triangularHexagonVertex r
        (show 1 + i ∈ {k : ℕ | k < 6 * r} by rw [Set.mem_ofPred_eq]; omega)
        (show 1 + j ∈ {k : ℕ | k < 6 * r} by rw [Set.mem_ofPred_eq]; omega) hEq
      omega
  have hnot_edges : s(triangularHexagonVertex r 0, triangularHexagonVertex r 1) ∉
      tailWalk.edges := by
    intro he
    have hlen1 : tailWalk.length = 1 := by
      have he_rev : s(triangularHexagonVertex r 1, triangularHexagonVertex r 0) ∈
          tailWalk.edges := by rwa [Sym2.eq_swap]
      exact hpath.length_eq_one_of_mem_edges he_rev
    have hlen_eq : tailWalk.length = m := by
      dsimp only [tailWalk]; rw [Walk.length_copy, Walk.length_ofChain]
    omega
  have hcyc0 : (Walk.cons (hadj 0) tailWalk).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨hpath, hnot_edges⟩
  have hEq : triangularHexagonCycle hr =
      (Walk.cons (hadj 0) tailWalk).copy (triangularHexagonVertex_zero_right r)
        (triangularHexagonVertex_zero_right r) := by
    apply Walk.ext_support
    rw [triangularHexagonCycle_def, Walk.support_copy, ← hm, Walk.ofChain_succ_cons,
      Walk.support_copy, Walk.support_cons, Walk.support_cons, Walk.support_copy]
    simp only [tailWalk, Walk.support_copy]
  rw [hEq, Walk.isCycle_copy]
  exact hcyc0

/-- The vertex support of `Combinatorics.Grid.triangularHexagonCycle` $hr$ as a `Finset` equals
`Combinatorics.Grid.triangularSphere` $0\;r$. -/
theorem support_triangularHexagonCycle_toFinset_eq_triangularSphere {r : ℕ} (hr : 1 ≤ r) :
    (triangularHexagonCycle hr).support.toFinset = triangularSphere 0 r := by
  ext p
  rw [List.mem_toFinset, mem_support_triangularHexagonCycle hr]

/-- Every hexagonal sphere $S^{\mathrm{tri}}_r(c)$ of radius $r \ge 1$ in the triangular lattice
contains $6r$ vertices. -/
@[simp, grind =]
theorem card_triangularSphere (c : ℤ × ℤ) {r : ℕ} (hr : 1 ≤ r) :
    (triangularSphere c r).card = 6 * r := by
  rw [← triangularSphere_map_add_left c r, Finset.card_map, ← Fintype.card_coe,
    ← Fintype.card_congr (triangularHexagonEquiv hr), Fintype.card_fin]

/-- Every closed hexagonal ball $B^{\mathrm{tri}}_r(c)$ of radius $r \in \mathbb{N}$ in the
triangular lattice contains $1 + 3 r (r + 1)$ vertices (the $r$-th centered hexagonal number). -/
@[simp, grind =]
theorem card_triangularBall (c : ℤ × ℤ) (r : ℕ) :
    (triangularBall c r).card = 1 + 3 * r * (r + 1) := by
  induction r with
  | zero =>
    rw [triangularBall_zero, Finset.card_singleton]
  | succ r ih =>
    have hsub : triangularBall c r ⊆ triangularBall c (r + 1) :=
      triangularBall_mono c (Nat.le_succ r)
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [← triangularSphere_eq_sdiff c r, card_triangularSphere c (by omega : 1 ≤ r + 1),
      ih] at hsdiff
    rw [← hsdiff]
    calc
      6 * (r + 1) + (1 + 3 * r * (r + 1)) = 1 + (3 * r + 6) * (r + 1) := by
        rw [Nat.add_mul]
        omega
      _ = 1 + 3 * (r + 1) * (r + 1 + 1) := by
        have hmul : (3 * r + 6) * (r + 1) = 3 * (r + 1) * (r + 2) := by
          rw [show 3 * r + 6 = 3 * (r + 2) by omega, Nat.mul_right_comm]
        simpa [Nat.add_assoc] using hmul

end Combinatorics.Grid

end TriangularHexagonBoundaryCycle
