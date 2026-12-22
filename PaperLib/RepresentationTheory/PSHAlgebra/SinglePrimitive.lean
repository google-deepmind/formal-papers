module

public import PaperLib.RepresentationTheory.PSHAlgebra.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-Primitive Square Splitting and Divided-Power Generator Chains

Zelevinsky's generator-chain theory for the subalgebra attached to a single primitive element
$\rho$ of a positive self-adjoint Hopf (PSH) algebra under standard Lean axioms:
- Pure-primitive degree divisibility (`dvd_deg_of_isPurePrim`) and canonical square splitting
  $e_\rho^2 = e_\alpha + e_\beta$ into two distinct pure-$\rho$ basis elements of degree
  $2 \deg(\rho)$, bundled as an ordered orientation `PrimSplit`.
- Existence and uniqueness of the elementary and complete divided-power generator chains
  $e_k(\rho)$ (`elemGen`) and $h_k(\rho)$ (`compGen`) associated to any ordered splitting
  $(\alpha, \beta)$, together with their adjoint shift formulas, cross-vanishing in degree
  $a \ge 2$, and divided-power Hopf comultiplication laws.
- The alternating generating-function identity
  $\sum_{i=0}^{n} (-1)^i e_i(\rho) h_{n-i}(\rho) = \delta_{n, 0} \cdot 1$.

## Main declarations

- `RepresentationTheory.PSHAlgebra.dvd_deg_of_isPurePrim`,
  `RepresentationTheory.PSHAlgebra.adj_ne_zero_of_isPurePrim`: every pure-$\rho$ basis element has
  degree divisible by $\deg(\rho)$ and nonzero $\mathrm{adj}(e_\rho)$-image in positive degree.
- `RepresentationTheory.PSHAlgebra.IsPrimSplit`,
  `RepresentationTheory.PSHAlgebra.isPrimSplit_of_sq_eq`,
  `RepresentationTheory.PSHAlgebra.exists_isPrimSplit`,
  `RepresentationTheory.PSHAlgebra.PrimSplit`, `RepresentationTheory.PSHAlgebra.PrimSplit.swap`,
  `RepresentationTheory.PSHAlgebra.PrimSplit.ofSqEq`,
  `RepresentationTheory.PSHAlgebra.defaultPrimSplit`: canonical square splitting
  $e_\rho^2 = e_\alpha + e_\beta$ and bundled ordered splittings.
- `RepresentationTheory.PSHAlgebra.elemBasis`, `RepresentationTheory.PSHAlgebra.compBasis`,
  `RepresentationTheory.PSHAlgebra.elemGen`, `RepresentationTheory.PSHAlgebra.compGen`,
  `RepresentationTheory.PSHAlgebra.eq_elemBasis_of_isPurePrim`,
  `RepresentationTheory.PSHAlgebra.eq_compBasis_of_isPurePrim`,
  `RepresentationTheory.PSHAlgebra.eq_elemGen_of_isPurePrim`,
  `RepresentationTheory.PSHAlgebra.eq_compGen_of_isPurePrim`,
  `RepresentationTheory.PSHAlgebra.existsUnique_elemBasis_chain`,
  `RepresentationTheory.PSHAlgebra.existsUnique_compBasis_chain`: elementary and complete
  generator chains and their uniqueness characterizations.
- `RepresentationTheory.PSHAlgebra.adj_elemGen_elemGen`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_compGen`,
  `RepresentationTheory.PSHAlgebra.adj_elemGen_compGen_of_two_le`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_elemGen_of_two_le`,
  `RepresentationTheory.PSHAlgebra.adj_elemGen_mul`,
  `RepresentationTheory.PSHAlgebra.adj_compGen_mul`,
  `RepresentationTheory.PSHAlgebra.sum_alternating_elemGen_mul_compGen`: divided-power adjoint
  action, Hopf comultiplication, and alternating generating-function identity.

## References

* Ehud Meir, *The Image of Functor Morphing*, arXiv:2603.26368 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace RepresentationTheory.PSHAlgebra

/-! ### Pure-primitive degree divisibility and canonical square splitting -/

section Splitting

variable {P : PSHAlgebra} {ρ : P.Primitive}

/-- Any basis element occurring in the support of $e_\alpha \cdot e_\beta$ has degree
$\deg(\alpha) + \deg(\beta)$. -/
lemma deg_eq_add_of_mem_support_mul {α β γ : Σ n, P.Ω n}
    (hγ : γ ∈ (P.ofBasis α * P.ofBasis β).support) : γ.1 = α.1 + β.1 := by
  rw [Finsupp.mem_support_iff, ofBasis_mul_apply] at hγ
  by_contra hne; exact hγ (by rw [structConst_eq_zero_of_ne P (Ne.symm hne), Nat.cast_zero])

/-- Any basis element $\beta$ occurring in the support of $\mathrm{adj}(e_\alpha)(e_\gamma)$
satisfies $\deg(\alpha) + \deg(\beta) = \deg(\gamma)$. -/
lemma add_deg_eq_of_mem_support_adj {α γ β : Σ n, P.Ω n}
    (hβ : β ∈ (P.adj (P.ofBasis α) (P.ofBasis γ)).support) : α.1 + β.1 = γ.1 := by
  rw [Finsupp.mem_support_iff, adj_ofBasis_apply] at hβ
  by_contra hne; exact hβ (by rw [structConst_eq_zero_of_ne P hne, Nat.cast_zero])

private lemma mem_support_add_ofBasis {ω₁ ω₂ : Σ n, P.Ω n} (hne : ω₁ ≠ ω₂) :
    ω₁ ∈ (P.ofBasis ω₁ + P.ofBasis ω₂).support ∧
      ω₂ ∈ (P.ofBasis ω₁ + P.ofBasis ω₂).support := by
  simp [Finsupp.mem_support_iff, ofBasis_apply, hne, hne.symm]

private lemma eq_or_eq_of_inner_add_ofBasis_pos {ω ω₁ ω₂ : Σ n, P.Ω n}
    (h : 0 < P.inner (P.ofBasis ω) (P.ofBasis ω₁ + P.ofBasis ω₂)) : ω = ω₁ ∨ ω = ω₂ := by
  rw [inner_ofBasis_left, add_apply, ofBasis_apply, ofBasis_apply] at h
  by_cases h1 : ω₁ = ω
  · exact Or.inl h1.symm
  · by_cases h2 : ω₂ = ω
    · exact Or.inr h2.symm
    · rw [ite_eq_right h1, ite_eq_right h2] at h; omega

/-- Every pure-$\rho$ basis element of positive degree has a nonzero image under
$\mathrm{adj}(e_\rho)$. -/
theorem adj_ne_zero_of_isPurePrim {ω : Σ n, P.Ω n} (hω : P.IsPurePrim ρ ω) (hpos : 1 ≤ ω.1) :
    P.adj (P.ofBasis ρ.val) (P.ofBasis ω) ≠ 0 := by
  obtain ⟨τ, hτ⟩ := P.exists_primitive_adj_ne_zero ω hpos
  by_cases h : τ = ρ
  · rwa [← h]
  · exact absurd ((P.isPurePrim_iff ρ ω).mp hω τ h) hτ

/-- Every pure-$\rho$ basis element has degree divisible by $\deg(\rho)$. -/
theorem dvd_deg_of_isPurePrim {ω : Σ n, P.Ω n} (hω : P.IsPurePrim ρ ω) : ρ.val.1 ∣ ω.1 := by
  suffices ∀ n (η : P.Ω n), P.IsPurePrim ρ ⟨n, η⟩ → ρ.val.1 ∣ n from this ω.1 ω.2 hω
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro η hη; rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact dvd_zero _
    · obtain ⟨⟨m, ζ⟩, hζ⟩ :=
        Finsupp.support_nonempty_iff.mpr (adj_ne_zero_of_isPurePrim hη hpos)
      have hsum := add_deg_eq_of_mem_support_adj hζ; dsimp only at hsum
      have hζp := (P.isPurePrim_def ρ _).mpr
        (P.isSupportedOn_of_mem_support_adj ((P.isPurePrim_def ρ _).mp hη) hζ)
      obtain ⟨k, hk⟩ := ih m (by have := ρ.property.1; omega) ζ hζp
      exact ⟨k + 1, by rw [← hsum, hk, mul_add, mul_one, add_comm]⟩

/-- The primitive $\rho$ itself is the unique pure-$\rho$ basis element of degree $\deg(\rho)$. -/
theorem eq_self_of_isPurePrim_of_deg_eq {ω : Σ n, P.Ω n} (hω : P.IsPurePrim ρ ω)
    (hdeg : ω.1 = ρ.val.1) : ω = ρ.val := by
  have hne := adj_ne_zero_of_isPurePrim hω (by have := ρ.property.1; omega)
  rw [P.adj_ofBasis_of_deg_eq hdeg.symm] at hne
  by_contra hne'; exact hne (ite_eq_right (Ne.symm hne'))

private lemma inner_ofBasis_sq_self (P : PSHAlgebra) (ρ : P.Primitive) :
    P.inner (P.ofBasis ρ.val ^ 2) (P.ofBasis ρ.val ^ 2) = 2 := by
  rw [sq, ← inner_adj, P.adj_ofBasis_mul_of_isPrimitive ρ.property, adj_ofBasis_self, one_mul,
    mul_one,
    map_add, AddMonoidHom.add_apply, inner_ofBasis_right, ofBasis_apply, ite_eq_left rfl]
  omega

/-- An ordered splitting of the square of a primitive $\rho$: two distinct pure-$\rho$ basis
elements $\alpha, \beta \in \Omega_{2 \deg(\rho)}$ satisfying $e_\rho^2 = e_\alpha + e_\beta$. -/
def IsPrimSplit (P : PSHAlgebra) (ρ : P.Primitive) (α β : P.Ω (2 * ρ.val.1)) : Prop :=
  α ≠ β ∧ P.IsPurePrim ρ ⟨2 * ρ.val.1, α⟩ ∧ P.IsPurePrim ρ ⟨2 * ρ.val.1, β⟩ ∧
    P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩

lemma isPrimSplit_def (P : PSHAlgebra) (ρ : P.Primitive) (α β : P.Ω (2 * ρ.val.1)) :
    P.IsPrimSplit ρ α β ↔
      α ≠ β ∧ P.IsPurePrim ρ ⟨2 * ρ.val.1, α⟩ ∧ P.IsPurePrim ρ ⟨2 * ρ.val.1, β⟩ ∧
        P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩ := Iff.rfl

@[simp, grind =] lemma isPrimSplit_iff {α β : P.Ω (2 * ρ.val.1)} :
    P.IsPrimSplit ρ α β ↔
      α ≠ β ∧ P.IsPurePrim ρ ⟨2 * ρ.val.1, α⟩ ∧ P.IsPurePrim ρ ⟨2 * ρ.val.1, β⟩ ∧
        P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩ := Iff.rfl

/-- Swapping the two constituents of an ordered primitive splitting yields the opposite primitive
splitting. -/
theorem IsPrimSplit.symm {α β : P.Ω (2 * ρ.val.1)} (hs : P.IsPrimSplit ρ α β) :
    P.IsPrimSplit ρ β α :=
  ⟨hs.1.symm, hs.2.2.1, hs.2.1, by rw [hs.2.2.2, add_comm]⟩

/-- Any ordered pair $(\alpha, \beta)$ in $\Omega_{2 \deg(\rho)}$ satisfying
$e_\rho^2 = e_\alpha + e_\beta$ automatically has $\alpha \ne \beta$ and pure-$\rho$ constituents,
hence forms a primitive splitting. -/
theorem isPrimSplit_of_sq_eq {α β : P.Ω (2 * ρ.val.1)}
    (hsq : P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩) :
    P.IsPrimSplit ρ α β := by
  have hne : α ≠ β := fun heq ↦ by
    subst heq; have hnorm := inner_ofBasis_sq_self P ρ
    simp only [hsq, map_add, AddMonoidHom.add_apply, inner_ofBasis_ofBasis] at hnorm; omega
  have hne_sig : (⟨2 * ρ.val.1, α⟩ : Σ n, P.Ω n) ≠ ⟨2 * ρ.val.1, β⟩ :=
    fun h ↦ hne (eq_of_heq (Sigma.mk.inj h).2)
  have hsq' : P.ofBasis ρ.val * P.ofBasis ρ.val =
      P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩ := by rwa [← sq]
  have hp_self := (P.isPurePrim_def ρ _).mp (P.isPurePrim_self ρ)
  have hmem := mem_support_add_ofBasis hne_sig
  exact ⟨hne,
    (P.isPurePrim_def ρ _).mpr
      (P.isSupportedOn_of_mem_support_mul hp_self hp_self (hsq'.symm ▸ hmem.1)),
    (P.isPurePrim_def ρ _).mpr
      (P.isSupportedOn_of_mem_support_mul hp_self hp_self (hsq'.symm ▸ hmem.2)),
    hsq⟩

/-- Canonical square splitting: for every primitive $\rho$, $e_\rho^2 = e_\alpha + e_\beta$ for
two distinct pure-$\rho$ basis elements $\alpha, \beta \in \Omega_{2 \deg(\rho)}$. -/
theorem exists_isPrimSplit (P : PSHAlgebra) (ρ : P.Primitive) :
    ∃ α β : P.Ω (2 * ρ.val.1), P.IsPrimSplit ρ α β := by
  obtain ⟨α', β', hne', hsq'⟩ := inner_self_eq_two_of_isPos
    (by rw [sq]; exact isPos_mul (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis ρ.val))
    (inner_ofBasis_sq_self P ρ)
  have hsq_mul : P.ofBasis ρ.val * P.ofBasis ρ.val = P.ofBasis α' + P.ofBasis β' := by rwa [← sq]
  have hmem := mem_support_add_ofBasis hne'
  have hα_deg : 2 * ρ.val.1 = α'.1 := by
    have := deg_eq_add_of_mem_support_mul (hsq_mul.symm ▸ hmem.1); omega
  have hβ_deg : 2 * ρ.val.1 = β'.1 := by
    have := deg_eq_add_of_mem_support_mul (hsq_mul.symm ▸ hmem.2); omega
  refine ⟨P.castΩ hα_deg.symm α'.2, P.castΩ hβ_deg.symm β'.2, isPrimSplit_of_sq_eq ?_⟩
  rw [P.sigma_castΩ_eq α' hα_deg, P.sigma_castΩ_eq β' hβ_deg, hsq']

private lemma isPrimSplit_structConst {α β : P.Ω (2 * ρ.val.1)} (hs : P.IsPrimSplit ρ α β) :
    P.structConst ρ.val ρ.val ⟨2 * ρ.val.1, α⟩ = 1 ∧
      P.structConst ρ.val ρ.val ⟨2 * ρ.val.1, β⟩ = 1 := by
  have hne_sig : (⟨2 * ρ.val.1, α⟩ : Σ n, P.Ω n) ≠ ⟨2 * ρ.val.1, β⟩ :=
    fun h ↦ hs.1 (eq_of_heq (Sigma.mk.inj h).2)
  have hsq : P.ofBasis ρ.val * P.ofBasis ρ.val =
      P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩ := by rw [← sq]; exact hs.2.2.2
  have h1 := congrArg (fun z : P.Carrier ↦ z ⟨2 * ρ.val.1, α⟩) hsq
  have h2 := congrArg (fun z : P.Carrier ↦ z ⟨2 * ρ.val.1, β⟩) hsq
  rw [ofBasis_mul_apply, add_apply, ofBasis_apply, ofBasis_apply, ite_eq_left rfl,
    ite_eq_right hne_sig.symm, add_zero] at h1
  rw [ofBasis_mul_apply, add_apply, ofBasis_apply, ofBasis_apply, ite_eq_right hne_sig,
    ite_eq_left rfl, zero_add] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Both degree-$2\deg(\rho)$ constituents in a primitive splitting map back to $e_\rho$ under
$\mathrm{adj}(e_\rho)$: left constituent $\alpha$. -/
theorem IsPrimSplit.adj_left {α β : P.Ω (2 * ρ.val.1)} (hs : P.IsPrimSplit ρ α β) :
    P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨2 * ρ.val.1, α⟩) = P.ofBasis ρ.val := by
  have hsum : P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨2 * ρ.val.1, α⟩) +
      P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨2 * ρ.val.1, β⟩) = P.ofBasis ρ.val + P.ofBasis ρ.val := by
    rw [← map_add, ← hs.2.2.2, sq, P.adj_ofBasis_mul_of_isPrimitive ρ.property, adj_ofBasis_self,
      one_mul, mul_one]
  have hsc := isPrimSplit_structConst hs
  have hposα := isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis ⟨2 * ρ.val.1, α⟩)
  have hposβ := isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis ⟨2 * ρ.val.1, β⟩)
  refine Finsupp.ext fun η ↦ ?_
  by_cases hη : η = ρ.val
  · subst hη; rw [adj_ofBasis_apply, hsc.1, ofBasis_apply, ite_eq_left rfl, Nat.cast_one]
  · have hval := congrArg (fun z : P.Carrier ↦ z η) hsum
    simp only [add_apply, ofBasis_apply, ite_eq_right (Ne.symm hη), add_zero] at hval
    rw [ofBasis_apply, ite_eq_right (Ne.symm hη)]; linarith [hposα η, hposβ η]

/-- Both degree-$2\deg(\rho)$ constituents in a primitive splitting map back to $e_\rho$ under
$\mathrm{adj}(e_\rho)$: right constituent $\beta$. -/
theorem IsPrimSplit.adj_right {α β : P.Ω (2 * ρ.val.1)} (hs : P.IsPrimSplit ρ α β) :
    P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨2 * ρ.val.1, β⟩) = P.ofBasis ρ.val := hs.symm.adj_left

/-- Bundled ordered splitting $(\alpha, \beta)$ of $e_\rho^2 = e_\alpha + e_\beta$ in
$\Omega_{2 \deg(\rho)}$, orienting the elementary and complete generator chains of $\rho$. -/
@[ext]
structure PrimSplit (P : PSHAlgebra) (ρ : P.Primitive) where
  /-- The elementary constituent $\alpha \in \Omega_{2 \deg(\rho)}$ of $e_\rho^2$. -/
  α : P.Ω (2 * ρ.val.1)
  /-- The complete constituent $\beta \in \Omega_{2 \deg(\rho)}$ of $e_\rho^2$. -/
  β : P.Ω (2 * ρ.val.1)
  /-- Proof that $(\alpha, \beta)$ is an ordered splitting of $e_\rho^2$. -/
  is_primSplit : P.IsPrimSplit ρ α β

/-- Construct an ordered `PrimSplit` directly from $e_\rho^2 = e_\alpha + e_\beta$. -/
def PrimSplit.ofSqEq {α β : P.Ω (2 * ρ.val.1)}
    (hsq : P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩) :
    P.PrimSplit ρ :=
  ⟨α, β, isPrimSplit_of_sq_eq hsq⟩

lemma PrimSplit.ofSqEq_def {α β : P.Ω (2 * ρ.val.1)}
    (hsq : P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩) :
    PrimSplit.ofSqEq hsq = ⟨α, β, isPrimSplit_of_sq_eq hsq⟩ := rfl

@[simp, grind =] lemma PrimSplit.ofSqEq_α {α β : P.Ω (2 * ρ.val.1)}
    (hsq : P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩) :
    (PrimSplit.ofSqEq hsq).α = α := rfl

@[simp, grind =] lemma PrimSplit.ofSqEq_β {α β : P.Ω (2 * ρ.val.1)}
    (hsq : P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, α⟩ + P.ofBasis ⟨2 * ρ.val.1, β⟩) :
    (PrimSplit.ofSqEq hsq).β = β := rfl

/-- Swap the orientation $(\alpha, \beta) \mapsto (\beta, \alpha)$ of a primitive splitting,
interchanging elementary and complete generators. -/
def PrimSplit.swap (s : P.PrimSplit ρ) : P.PrimSplit ρ := ⟨s.β, s.α, s.is_primSplit.symm⟩

lemma PrimSplit.swap_def (s : P.PrimSplit ρ) : s.swap = ⟨s.β, s.α, s.is_primSplit.symm⟩ := rfl

@[simp, grind =] lemma PrimSplit.swap_α (s : P.PrimSplit ρ) : s.swap.α = s.β := rfl

@[simp, grind =] lemma PrimSplit.swap_β (s : P.PrimSplit ρ) : s.swap.β = s.α := rfl

@[simp, grind =] lemma PrimSplit.swap_swap (s : P.PrimSplit ρ) : s.swap.swap = s := rfl

lemma PrimSplit.ne (s : P.PrimSplit ρ) : s.α ≠ s.β := s.is_primSplit.1

lemma PrimSplit.isPurePrim_α (s : P.PrimSplit ρ) : P.IsPurePrim ρ ⟨2 * ρ.val.1, s.α⟩ :=
  s.is_primSplit.2.1

lemma PrimSplit.isPurePrim_β (s : P.PrimSplit ρ) : P.IsPurePrim ρ ⟨2 * ρ.val.1, s.β⟩ :=
  s.is_primSplit.2.2.1

lemma PrimSplit.sq_eq (s : P.PrimSplit ρ) :
    P.ofBasis ρ.val ^ 2 = P.ofBasis ⟨2 * ρ.val.1, s.α⟩ + P.ofBasis ⟨2 * ρ.val.1, s.β⟩ :=
  s.is_primSplit.2.2.2

lemma PrimSplit.adj_α (s : P.PrimSplit ρ) :
    P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨2 * ρ.val.1, s.α⟩) = P.ofBasis ρ.val :=
  s.is_primSplit.adj_left

lemma PrimSplit.adj_β (s : P.PrimSplit ρ) :
    P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) = P.ofBasis ρ.val :=
  s.is_primSplit.adj_right

/-- Arbitrary canonical choice of an ordered primitive splitting of $e_\rho^2$ for any primitive
$\rho$. -/
noncomputable def defaultPrimSplit (P : PSHAlgebra) (ρ : P.Primitive) : P.PrimSplit ρ :=
  ⟨(P.exists_isPrimSplit ρ).choose, (P.exists_isPrimSplit ρ).choose_spec.choose,
    (P.exists_isPrimSplit ρ).choose_spec.choose_spec⟩

lemma defaultPrimSplit_def (P : PSHAlgebra) (ρ : P.Primitive) :
    P.defaultPrimSplit ρ =
      ⟨(P.exists_isPrimSplit ρ).choose, (P.exists_isPrimSplit ρ).choose_spec.choose,
        (P.exists_isPrimSplit ρ).choose_spec.choose_spec⟩ := rfl

/-- Every primitive of a PSH-algebra admits an ordered primitive splitting. -/
noncomputable instance instInhabitedPrimSplit (P : PSHAlgebra) (ρ : P.Primitive) :
    Inhabited (P.PrimSplit ρ) := ⟨P.defaultPrimSplit ρ⟩

end Splitting

/-! ### Unique elementary and complete generator chains -/

section GeneratorChains

variable {P : PSHAlgebra} {ρ : P.Primitive}

private lemma adj_beta_mul_rho (s : P.PrimSplit ρ) (x : P.Carrier)
    (hxβ : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) x = 0) :
    P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ρ.val * x) = P.adj (P.ofBasis ρ.val) x := by
  have hsub_eq : 2 * ρ.val.1 - ρ.val.1 = ρ.val.1 := by omega
  have hsc := (isPrimSplit_structConst s.is_primSplit).2
  rw [P.adj_ofBasis_mul ⟨2 * ρ.val.1, s.β⟩, Finset.sum_eq_single ρ.val.1]
  · rw [Finset.sum_eq_single ρ.val.2]
    · rw [Finset.sum_eq_single (P.castΩ hsub_eq.symm ρ.val.2)]
      · rw [P.sigma_castΩ_eq ρ.val hsub_eq, hsc, Nat.cast_one, one_zsmul, adj_ofBasis_self, one_mul]
      · intro α₃ _ hneα₃
        by_cases hc : P.structConst ρ.val ⟨2 * ρ.val.1 - ρ.val.1, α₃⟩ ⟨2 * ρ.val.1, s.β⟩ = 0
        · rw [hc, Nat.cast_zero, zero_zsmul]
        · have heq := eq_self_of_isPurePrim_of_deg_eq ((P.isPurePrim_def ρ _).mpr <|
            P.isSupportedOn_right_of_structConst_ne_zero
              ((P.isPurePrim_def ρ _).mp s.isPurePrim_β) hc) hsub_eq
          exact absurd
            (eq_of_heq (Sigma.mk.inj (heq.trans (P.sigma_castΩ_eq ρ.val hsub_eq).symm)).2) hneα₃
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro α₁ _ hneα₁; exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [P.adj_ofBasis_of_deg_eq (α := ⟨ρ.val.1, α₁⟩) (γ := ρ.val) rfl,
          ite_eq_right (fun heq ↦ hneα₁ (eq_of_heq (Sigma.mk.inj heq).2)), zero_mul, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j hj hne; rw [Finset.mem_range] at hj
    refine Finset.sum_eq_zero fun α₁ _ ↦ Finset.sum_eq_zero fun α₃ _ ↦ ?_
    rcases lt_trichotomy j ρ.val.1 with hlt | heq | hgt
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · by_cases hα3 : (⟨2 * ρ.val.1 - 0, α₃⟩ : Σ n, P.Ω n) = ⟨2 * ρ.val.1, s.β⟩
        · rw [hα3, hxβ, mul_zero, smul_zero]
        · rw [P.sigma_eq_unit_of_zero rfl α₁, structConst_unit_left, ite_eq_right hα3,
            Nat.cast_zero, zero_zsmul]
      · by_cases hc : P.structConst ⟨j, α₁⟩ ⟨2 * ρ.val.1 - j, α₃⟩ ⟨2 * ρ.val.1, s.β⟩ = 0
        · rw [hc, Nat.cast_zero, zero_zsmul]
        · have := Nat.le_of_dvd hjpos (dvd_deg_of_isPurePrim <| (P.isPurePrim_def ρ _).mpr <|
            P.isSupportedOn_left_of_structConst_ne_zero
              ((P.isPurePrim_def ρ _).mp s.isPurePrim_β) hc); omega
    · exact absurd heq hne
    · rw [P.adj_ofBasis_eq_zero_of_lt hgt, zero_mul, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by dsimp; omega)) h

private structure GenChainPrefix (s : P.PrimSplit ρ) (k : ℕ) where
  g : Fin (k + 1) → Σ n, P.Ω n
  deg : ∀ i, (g i).1 = i.val * ρ.val.1
  g2 : ∀ _ : 2 ≤ k, g ⟨2, by omega⟩ = ⟨2 * ρ.val.1, s.α⟩
  pure : ∀ i, P.IsPurePrim ρ (g i)
  adj_rho : ∀ (i : ℕ) (_ : i + 1 ≤ k),
    P.adj (P.ofBasis ρ.val) (P.ofBasis (g ⟨i + 1, by omega⟩)) = P.ofBasis (g ⟨i, by omega⟩)
  adj_beta : ∀ i, P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis (g i)) = 0
  uniq : ∀ (i : Fin (k + 1)) (ω : Σ n, P.Ω n), P.IsPurePrim ρ ω → ω.1 = i.val * ρ.val.1 →
      P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0 → ω = g i

private lemma genChainPrefix_base (s : P.PrimSplit ρ) : Nonempty (GenChainPrefix s 2) := by
  let g : Fin 3 → Σ n, P.Ω n := fun i ↦ match i with
    | ⟨0, _⟩ => ⟨0, P.unit⟩ | ⟨1, _⟩ => ρ.val | ⟨2, _⟩ => ⟨2 * ρ.val.1, s.α⟩
  have hne_sig : (⟨2 * ρ.val.1, s.α⟩ : Σ n, P.Ω n) ≠ ⟨2 * ρ.val.1, s.β⟩ :=
    fun h ↦ s.ne (eq_of_heq (Sigma.mk.inj h).2)
  have hρpos : 1 ≤ ρ.val.1 := ρ.property.1
  refine ⟨⟨g, ?_, fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨_ | _ | _ | i, hi⟩ <;> [simp [g]; simp [g]; simp [g]; omega]
  · rintro ⟨_ | _ | _ | i, hi⟩
    · exact P.isPurePrim_unit ρ
    · exact P.isPurePrim_self ρ
    · exact s.isPurePrim_α
    · omega
  · rintro (_ | _ | i) hi
    · simp only [g]; rw [adj_ofBasis_self, ofBasis_unit]
    · exact s.adj_α
    · omega
  · rintro ⟨_ | _ | _ | i, hi⟩
    · exact P.adj_ofBasis_unit (by dsimp; omega)
    · exact P.adj_ofBasis_eq_zero_of_lt (by simp [g]; omega)
    · exact (P.adj_ofBasis_of_deg_eq (α := ⟨2 * ρ.val.1, s.β⟩)
        (γ := ⟨2 * ρ.val.1, s.α⟩) rfl).trans (ite_eq_right hne_sig.symm)
    · omega
  · rintro ⟨_ | _ | _ | i, hi⟩ ω hωp hωdeg hωβ
    · exact P.sigma_eq_unit_of_zero (by simpa using hωdeg) ω.2
    · exact eq_self_of_isPurePrim_of_deg_eq hωp (by simpa using hωdeg)
    · have hωdeg2 : ω.1 = 2 * ρ.val.1 := by simpa using hωdeg
      obtain ⟨ξ, hξ⟩ :=
        Finsupp.support_nonempty_iff.mpr (adj_ne_zero_of_isPurePrim hωp (by omega))
      have hξdeg : ξ.1 = ρ.val.1 := by have := add_deg_eq_of_mem_support_adj hξ; omega
      have hξp := (P.isPurePrim_def ρ _).mpr <|
        P.isSupportedOn_of_mem_support_adj ((P.isPurePrim_def ρ _).mp hωp) hξ
      rw [eq_self_of_isPurePrim_of_deg_eq hξp hξdeg] at hξ
      have hpos : 0 < P.inner (P.ofBasis ω)
          (P.ofBasis ⟨2 * ρ.val.1, s.α⟩ + P.ofBasis ⟨2 * ρ.val.1, s.β⟩) := by
        rw [← s.sq_eq, sq, ← inner_adj, inner_ofBasis_right]
        have := isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis ω) ρ.val
        have := Finsupp.mem_support_iff.mp hξ; omega
      rcases eq_or_eq_of_inner_add_ofBasis_pos hpos with rfl | rfl
      · rfl
      · rw [adj_ofBasis_self, ← ofBasis_unit] at hωβ; exact absurd hωβ (P.ofBasis_ne_zero _)
    · omega

private lemma genChainPrefix_step (s : P.PrimSplit ρ) {k : ℕ} (hk : 2 ≤ k)
    (C : GenChainPrefix s k) :
    ∃ ω : Σ n, P.Ω n, ω.1 = (k + 1) * ρ.val.1 ∧ P.IsPurePrim ρ ω ∧
      P.adj (P.ofBasis ρ.val) (P.ofBasis ω) = P.ofBasis (C.g ⟨k, Nat.lt_succ_self k⟩) ∧
      P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0 ∧
      (∀ η : Σ n, P.Ω n, P.IsPurePrim ρ η → η.1 = (k + 1) * ρ.val.1 →
        P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis η) = 0 → η = ω) := by
  let gk := C.g ⟨k, Nat.lt_succ_self k⟩; let gk1 := C.g ⟨k - 1, by omega⟩
  have hgk_adj : P.adj (P.ofBasis ρ.val) (P.ofBasis gk) = P.ofBasis gk1 := by
    have hk_eq : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
      Fin.ext (by dsimp; omega)
    simpa [gk, gk1, hk_eq] using C.adj_rho (k - 1) (by omega)
  have hnorm : P.inner (P.ofBasis ρ.val * P.ofBasis gk) (P.ofBasis ρ.val * P.ofBasis gk) = 2 := by
    rw [← inner_adj, P.adj_ofBasis_mul_of_isPrimitive ρ.property, adj_ofBasis_self, one_mul,
      hgk_adj,
      map_add, AddMonoidHom.add_apply, inner_ofBasis_right, ofBasis_apply, ite_eq_left rfl]
    have h2 : P.inner (P.ofBasis ρ.val * P.ofBasis gk1) (P.ofBasis gk) = 1 := by
      rw [inner_comm, ← inner_adj, hgk_adj, inner_ofBasis_ofBasis, ite_eq_left rfl]
    rw [h2]; omega
  obtain ⟨ω₁, ω₂, hne12, hprod⟩ := inner_self_eq_two_of_isPos
    (isPos_mul (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis gk)) hnorm
  have hβprod : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω₁) +
      P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω₂) = P.ofBasis gk1 := by
    rw [← map_add, ← hprod, adj_beta_mul_rho s _ (C.adj_beta ⟨k, Nat.lt_succ_self k⟩), hgk_adj]
  have hβ_split := add_eq_ofBasis_of_isPos
    (isPos_adj (P.isPos_ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.isPos_ofBasis ω₁))
    (isPos_adj (P.isPos_ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.isPos_ofBasis ω₂)) hβprod
  have hmem := mem_support_add_ofBasis hne12
  have hinfo : ∀ ω : Σ n, P.Ω n, ω ∈ (P.ofBasis ρ.val * P.ofBasis gk).support →
      P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0 →
      P.IsPurePrim ρ ω ∧ ω.1 = (k + 1) * ρ.val.1 ∧
        P.adj (P.ofBasis ρ.val) (P.ofBasis ω) = P.ofBasis gk := by
    intro ω hω hβω
    have hp := (P.isPurePrim_def ρ _).mpr <| P.isSupportedOn_of_mem_support_mul
      ((P.isPurePrim_def ρ _).mp (P.isPurePrim_self ρ))
      ((P.isPurePrim_def ρ _).mp (C.pure ⟨k, Nat.lt_succ_self k⟩)) hω
    have hdeg : ω.1 = (k + 1) * ρ.val.1 := by
      have h1 := deg_eq_add_of_mem_support_mul hω; rw [C.deg ⟨k, Nat.lt_succ_self k⟩] at h1
      dsimp only at h1; rw [h1, add_mul, one_mul, add_comm]
    have hcoeff : P.adj (P.ofBasis ρ.val) (P.ofBasis ω) gk = 1 := by
      rw [← inner_ofBasis_right, inner_adj, hprod, inner_ofBasis_left, add_apply,
        ofBasis_apply, ofBasis_apply]
      rw [hprod] at hω
      by_cases h1 : ω₁ = ω
      · subst h1; rw [ite_eq_left rfl, ite_eq_right hne12.symm]; omega
      · by_cases h2 : ω₂ = ω
        · subst h2; rw [ite_eq_right hne12, ite_eq_left rfl]; omega
        · rw [Finsupp.mem_support_iff, add_apply, ofBasis_apply, ofBasis_apply,
            ite_eq_right h1, ite_eq_right h2] at hω; exact absurd rfl hω
    refine ⟨hp, hdeg, Finsupp.ext fun η ↦ ?_⟩
    by_cases hη : η = gk
    · subst hη; rw [hcoeff, ofBasis_apply, ite_eq_left rfl]
    · rw [ofBasis_apply, ite_eq_right (Ne.symm hη)]; by_contra hne0
      have hη_mem := Finsupp.mem_support_iff.mpr hne0
      have hη_deg : η.1 = k * ρ.val.1 := by
        have h1 := add_deg_eq_of_mem_support_adj hη_mem; rw [hdeg, add_mul, one_mul] at h1; omega
      have hη_β := adj_eq_zero_of_le_of_isPos (P.isPos_ofBasis _) (P.isPos_ofBasis η)
        (isPos_sub_ofBasis_of_mem_support
          (isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis ω)) hη_mem)
        (by rw [adj_comm, hβω, map_zero])
      have hη_p := (P.isPurePrim_def ρ _).mpr <|
        P.isSupportedOn_of_mem_support_adj ((P.isPurePrim_def ρ _).mp hp) hη_mem
      exact hη (C.uniq ⟨k, Nat.lt_succ_self k⟩ η hη_p hη_deg hη_β)
  have hmem_of_β0 : ∀ η : Σ n, P.Ω n, P.IsPurePrim ρ η → η.1 = (k + 1) * ρ.val.1 →
      P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis η) = 0 → η = ω₁ ∨ η = ω₂ := by
    intro η hηp hηdeg hηβ
    obtain ⟨ξ, hξ⟩ := Finsupp.support_nonempty_iff.mpr
      (adj_ne_zero_of_isPurePrim hηp (by have := ρ.property.1; nlinarith))
    have hξdeg : ξ.1 = k * ρ.val.1 := by
      have h1 := add_deg_eq_of_mem_support_adj hξ; rw [hηdeg, add_mul, one_mul] at h1; omega
    have hξβ := adj_eq_zero_of_le_of_isPos (P.isPos_ofBasis _) (P.isPos_ofBasis ξ)
      (isPos_sub_ofBasis_of_mem_support (isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis η)) hξ)
      (by rw [adj_comm, hηβ, map_zero])
    have hξp := (P.isPurePrim_def ρ _).mpr <|
      P.isSupportedOn_of_mem_support_adj ((P.isPurePrim_def ρ _).mp hηp) hξ
    rw [C.uniq ⟨k, Nat.lt_succ_self k⟩ ξ hξp hξdeg hξβ] at hξ
    have hpos : 0 < P.inner (P.ofBasis η) (P.ofBasis ω₁ + P.ofBasis ω₂) := by
      rw [← hprod, ← inner_adj, inner_ofBasis_right]
      have hnonneg : 0 ≤ P.adj (P.ofBasis ρ.val) (P.ofBasis η) gk :=
        isPos_adj (P.isPos_ofBasis ρ.val) (P.isPos_ofBasis η) gk
      have hne0 : P.adj (P.ofBasis ρ.val) (P.ofBasis η) gk ≠ 0 := Finsupp.mem_support_iff.mp hξ
      omega
    exact eq_or_eq_of_inner_add_ofBasis_pos hpos
  rcases hβ_split with ⟨h1ne, h2z⟩ | ⟨h1z, h2ne⟩
  · obtain ⟨hp, hd, hadj⟩ := hinfo ω₂ (hprod.symm ▸ hmem.2) h2z
    refine ⟨ω₂, hd, hp, hadj, h2z, fun η hηp hηdeg hηβ ↦ ?_⟩
    rcases hmem_of_β0 η hηp hηdeg hηβ with rfl | rfl
    · exact absurd (by rw [← h1ne, hηβ]) (P.ofBasis_ne_zero _)
    · rfl
  · obtain ⟨hp, hd, hadj⟩ := hinfo ω₁ (hprod.symm ▸ hmem.1) h1z
    refine ⟨ω₁, hd, hp, hadj, h1z, fun η hηp hηdeg hηβ ↦ ?_⟩
    rcases hmem_of_β0 η hηp hηdeg hηβ with rfl | rfl
    · rfl
    · exact absurd (by rw [← h2ne, hηβ]) (P.ofBasis_ne_zero _)

private lemma exists_genChainPrefix (s : P.PrimSplit ρ) (k : ℕ) (hk : 2 ≤ k) :
    Nonempty (GenChainPrefix s k) := by
  induction k, hk using Nat.le_induction with
  | base => exact genChainPrefix_base s
  | succ k hk ih =>
    obtain ⟨C⟩ := ih; obtain ⟨ω, hωdeg, hωp, hωadj, hωβ, hωuniq⟩ := genChainPrefix_step s hk C
    let g' : Fin (k + 2) → Σ n, P.Ω n := fun i ↦
      if hi : i.val ≤ k then C.g ⟨i.val, by omega⟩ else ω
    refine ⟨⟨g', fun i ↦ ?_, fun _ ↦ by simp only [g', hk, ↓reduceDIte]; exact C.g2 hk,
      fun i ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_, fun i η hηp hηdeg hηβ ↦ ?_⟩⟩
    · by_cases hi : i.val ≤ k
      · simp only [g', hi, ↓reduceDIte]; exact C.deg ⟨i.val, by omega⟩
      · have hi_eq : i.val = k + 1 := by omega
        simp only [g', dite_eq_right hi, hωdeg, hi_eq]
    · by_cases hi : i.val ≤ k
      · simp only [g', hi, ↓reduceDIte]; exact C.pure ⟨i.val, by omega⟩
      · simp only [g', hi, ↓reduceDIte]; exact hωp
    · by_cases hik : i + 1 ≤ k
      · simp only [g', hik, show i ≤ k by omega, ↓reduceDIte]; exact C.adj_rho i hik
      · have hieq : i = k := by omega
        subst hieq; simp only [g', le_refl, ↓reduceDIte, show ¬ i + 1 ≤ i by omega]; exact hωadj
    · by_cases hi : i.val ≤ k
      · simp only [g', hi, ↓reduceDIte]; exact C.adj_beta ⟨i.val, by omega⟩
      · simp only [g', hi, ↓reduceDIte]; exact hωβ
    · by_cases hi : i.val ≤ k
      · simp only [g', hi, ↓reduceDIte]; exact C.uniq ⟨i.val, by omega⟩ η hηp hηdeg hηβ
      · have hi_eq : i.val = k + 1 := by omega
        simp only [g', hi, ↓reduceDIte]; exact hωuniq η hηp (by rwa [hi_eq] at hηdeg) hηβ

/-- Existence of the pure-$\rho$ elementary generator chain $(\varepsilon_k)_{k \ge 0}$ attached
to an ordered primitive splitting $s$, together with its $\mathrm{adj}(e_\rho)$-shift,
$\mathrm{adj}(e_\beta)$-annihilation, and uniqueness properties. -/
theorem exists_genChain (s : P.PrimSplit ρ) :
    ∃ g : ∀ k : ℕ, P.Ω (k * ρ.val.1), g 2 = s.α ∧
      (∀ k, P.IsPurePrim ρ ⟨k * ρ.val.1, g k⟩) ∧
      (∀ k, P.adj (P.ofBasis ρ.val) (P.ofBasis ⟨(k + 1) * ρ.val.1, g (k + 1)⟩) =
        P.ofBasis ⟨k * ρ.val.1, g k⟩) ∧
      (∀ k, P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ⟨k * ρ.val.1, g k⟩) = 0) ∧
      (∀ k (ω : Σ n, P.Ω n), P.IsPurePrim ρ ω → ω.1 = k * ρ.val.1 →
        P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0 → ω = ⟨k * ρ.val.1, g k⟩) := by
  let pref (m : ℕ) : GenChainPrefix s (max m 2) :=
    Classical.choice (exists_genChainPrefix s (max m 2) (le_max_right m 2))
  let g (k : ℕ) : P.Ω (k * ρ.val.1) :=
    P.castΩ ((pref k).deg ⟨k, by omega⟩) ((pref k).g ⟨k, by omega⟩).2
  have hg_sig : ∀ k, (⟨k * ρ.val.1, g k⟩ : Σ n, P.Ω n) = (pref k).g ⟨k, by omega⟩ := fun k ↦
    P.sigma_castΩ_eq ((pref k).g ⟨k, by omega⟩) ((pref k).deg ⟨k, by omega⟩).symm
  have hg_uniq : ∀ k (ω : Σ n, P.Ω n), P.IsPurePrim ρ ω → ω.1 = k * ρ.val.1 →
      P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0 → ω = ⟨k * ρ.val.1, g k⟩ :=
    fun k ω hp hd hβ ↦ (hg_sig k).symm ▸ (pref k).uniq ⟨k, by omega⟩ ω hp hd hβ
  refine ⟨g, eq_of_heq (Sigma.mk.inj ((hg_sig 2).trans ((pref 2).g2 (by omega)))).2,
    fun k ↦ (hg_sig k).symm ▸ (pref k).pure ⟨k, by omega⟩, fun k ↦ ?_,
    fun k ↦ (hg_sig k).symm ▸ (pref k).adj_beta ⟨k, by omega⟩, hg_uniq⟩
  have h1 := hg_sig (k + 1)
  have h2 : (pref (k + 1)).g ⟨k, by omega⟩ = ⟨k * ρ.val.1, g k⟩ :=
    hg_uniq k _ ((pref (k + 1)).pure ⟨k, by omega⟩) ((pref (k + 1)).deg ⟨k, by omega⟩)
      ((pref (k + 1)).adj_beta ⟨k, by omega⟩)
  rw [h1, ← h2]; exact (pref (k + 1)).adj_rho k (by omega)

/-- The $k$-th elementary generator basis element $\varepsilon_k \in \Omega_{k \deg(\rho)}$
attached to an ordered primitive splitting $s = (\alpha, \beta)$ of $\rho$, characterized as the
unique pure-$\rho$ basis element of degree $k \deg(\rho)$ annihilated by
$\mathrm{adj}(e_\beta)$. -/
noncomputable def elemBasis (s : P.PrimSplit ρ) (k : ℕ) : P.Ω (k * ρ.val.1) :=
  (exists_genChain s).choose k

lemma elemBasis_def (s : P.PrimSplit ρ) (k : ℕ) :
    elemBasis s k = (exists_genChain s).choose k := rfl

/-- The $k$-th complete generator basis element $\eta_k \in \Omega_{k \deg(\rho)}$ attached to an
ordered primitive splitting $s = (\alpha, \beta)$ of $\rho$, characterized as the unique
pure-$\rho$ basis element of degree $k \deg(\rho)$ annihilated by $\mathrm{adj}(e_\alpha)$. -/
noncomputable def compBasis (s : P.PrimSplit ρ) (k : ℕ) : P.Ω (k * ρ.val.1) := elemBasis s.swap k

lemma compBasis_def (s : P.PrimSplit ρ) (k : ℕ) : compBasis s k = elemBasis s.swap k := rfl

/-- The $k$-th elementary generator $e_k(\rho) \in P.\mathrm{Carrier}$ associated to an ordered
primitive splitting $s$ of $\rho$. -/
noncomputable def elemGen (s : P.PrimSplit ρ) (k : ℕ) : P.Carrier :=
  P.ofBasis ⟨k * ρ.val.1, elemBasis s k⟩

lemma elemGen_def (s : P.PrimSplit ρ) (k : ℕ) :
    elemGen s k = P.ofBasis ⟨k * ρ.val.1, elemBasis s k⟩ := rfl

/-- The $k$-th complete generator $h_k(\rho) \in P.\mathrm{Carrier}$ associated to an ordered
primitive splitting $s$ of $\rho$. -/
noncomputable def compGen (s : P.PrimSplit ρ) (k : ℕ) : P.Carrier :=
  P.ofBasis ⟨k * ρ.val.1, compBasis s k⟩

lemma compGen_def (s : P.PrimSplit ρ) (k : ℕ) :
    compGen s k = P.ofBasis ⟨k * ρ.val.1, compBasis s k⟩ := rfl

/-- Every elementary generator basis element $\varepsilon_k$ is pure-$\rho$. -/
theorem isPurePrim_elemBasis (s : P.PrimSplit ρ) (k : ℕ) :
    P.IsPurePrim ρ ⟨k * ρ.val.1, elemBasis s k⟩ := (exists_genChain s).choose_spec.2.1 k

/-- Every complete generator basis element $\eta_k$ is pure-$\rho$. -/
theorem isPurePrim_compBasis (s : P.PrimSplit ρ) (k : ℕ) :
    P.IsPurePrim ρ ⟨k * ρ.val.1, compBasis s k⟩ := isPurePrim_elemBasis s.swap k

/-- Every elementary generator $\varepsilon_k$ is annihilated by $\mathrm{adj}(e_\beta)$. -/
theorem adj_β_elemGen (s : P.PrimSplit ρ) (k : ℕ) :
    P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (elemGen s k) = 0 :=
  (exists_genChain s).choose_spec.2.2.2.1 k

/-- Every complete generator $\eta_k$ is annihilated by $\mathrm{adj}(e_\alpha)$. -/
theorem adj_α_compGen (s : P.PrimSplit ρ) (k : ℕ) :
    P.adj (P.ofBasis ⟨2 * ρ.val.1, s.α⟩) (compGen s k) = 0 := adj_β_elemGen s.swap k

/-- Uniqueness of $\varepsilon_k$ in `Σ n, P.Ω n`: any pure-$\rho$ basis element $\omega$ of
degree $k \deg(\rho)$ annihilated by $\mathrm{adj}(e_\beta)$ equals $\varepsilon_k$. -/
theorem sigma_eq_elemBasis_of_isPurePrim (s : P.PrimSplit ρ) {k : ℕ} {ω : Σ n, P.Ω n}
    (hp : P.IsPurePrim ρ ω) (hd : ω.1 = k * ρ.val.1)
    (hβ : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0) :
    ω = ⟨k * ρ.val.1, elemBasis s k⟩ := (exists_genChain s).choose_spec.2.2.2.2 k ω hp hd hβ

/-- Uniqueness of $\eta_k$ in `Σ n, P.Ω n`: any pure-$\rho$ basis element $\omega$ of degree
$k \deg(\rho)$ annihilated by $\mathrm{adj}(e_\alpha)$ equals $\eta_k$. -/
theorem sigma_eq_compBasis_of_isPurePrim (s : P.PrimSplit ρ) {k : ℕ} {ω : Σ n, P.Ω n}
    (hp : P.IsPurePrim ρ ω) (hd : ω.1 = k * ρ.val.1)
    (hα : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.α⟩) (P.ofBasis ω) = 0) :
    ω = ⟨k * ρ.val.1, compBasis s k⟩ := sigma_eq_elemBasis_of_isPurePrim s.swap hp hd hα

/-- Uniqueness of the $k$-th elementary basis element $\varepsilon_k \in \Omega_{k \deg(\rho)}$:
any pure-$\rho$ basis element in $\Omega_{k \deg(\rho)}$ annihilated by $\mathrm{adj}(e_\beta)$
equals `elemBasis s k`. -/
theorem eq_elemBasis_of_isPurePrim (s : P.PrimSplit ρ) {k : ℕ} {ω : P.Ω (k * ρ.val.1)}
    (hp : P.IsPurePrim ρ ⟨k * ρ.val.1, ω⟩)
    (hβ : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ⟨k * ρ.val.1, ω⟩) = 0) :
    ω = elemBasis s k :=
  eq_of_heq (Sigma.mk.inj (sigma_eq_elemBasis_of_isPurePrim s hp rfl hβ)).2

/-- Uniqueness of the $k$-th complete basis element $\eta_k \in \Omega_{k \deg(\rho)}$:
any pure-$\rho$ basis element in $\Omega_{k \deg(\rho)}$ annihilated by $\mathrm{adj}(e_\alpha)$
equals `compBasis s k`. -/
theorem eq_compBasis_of_isPurePrim (s : P.PrimSplit ρ) {k : ℕ} {ω : P.Ω (k * ρ.val.1)}
    (hp : P.IsPurePrim ρ ⟨k * ρ.val.1, ω⟩)
    (hα : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.α⟩) (P.ofBasis ⟨k * ρ.val.1, ω⟩) = 0) :
    ω = compBasis s k := eq_elemBasis_of_isPurePrim s.swap hp hα

/-- Uniqueness of $e_k(\rho)$ in `P.Carrier`: for any pure-$\rho$ basis element $\omega$ of degree
$k \deg(\rho)$ with $\mathrm{adj}(e_\beta)(e_\omega) = 0$, $e_\omega = e_k(\rho)$. -/
theorem eq_elemGen_of_isPurePrim (s : P.PrimSplit ρ) {k : ℕ} {ω : Σ n, P.Ω n}
    (hp : P.IsPurePrim ρ ω) (hd : ω.1 = k * ρ.val.1)
    (hβ : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ω) = 0) :
    P.ofBasis ω = elemGen s k := by
  rw [sigma_eq_elemBasis_of_isPurePrim s hp hd hβ, elemGen_def]

/-- Uniqueness of $h_k(\rho)$ in `P.Carrier`: for any pure-$\rho$ basis element $\omega$ of degree
$k \deg(\rho)$ with $\mathrm{adj}(e_\alpha)(e_\omega) = 0$, $e_\omega = h_k(\rho)$. -/
theorem eq_compGen_of_isPurePrim (s : P.PrimSplit ρ) {k : ℕ} {ω : Σ n, P.Ω n}
    (hp : P.IsPurePrim ρ ω) (hd : ω.1 = k * ρ.val.1)
    (hα : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.α⟩) (P.ofBasis ω) = 0) :
    P.ofBasis ω = compGen s k := eq_elemGen_of_isPurePrim s.swap hp hd hα

@[simp, grind =] lemma elemBasis_swap (s : P.PrimSplit ρ) (k : ℕ) :
    elemBasis s.swap k = compBasis s k := rfl

@[simp, grind =] lemma compBasis_swap (s : P.PrimSplit ρ) (k : ℕ) :
    compBasis s.swap k = elemBasis s k := by
  rw [compBasis_def, PrimSplit.swap_swap]

@[simp, grind =] lemma elemGen_swap (s : P.PrimSplit ρ) (k : ℕ) :
    elemGen s.swap k = compGen s k := rfl

@[simp, grind =] lemma compGen_swap (s : P.PrimSplit ρ) (k : ℕ) :
    compGen s.swap k = elemGen s k := by
  rw [compGen_def, compBasis_swap, elemGen_def]

@[simp, grind =] lemma sigma_elemBasis_zero (s : P.PrimSplit ρ) :
    (⟨0 * ρ.val.1, elemBasis s 0⟩ : Σ n, P.Ω n) = ⟨0, P.unit⟩ :=
  P.sigma_eq_unit_of_zero (Nat.zero_mul ρ.val.1) (elemBasis s 0)

@[simp, grind =] lemma sigma_compBasis_zero (s : P.PrimSplit ρ) :
    (⟨0 * ρ.val.1, compBasis s 0⟩ : Σ n, P.Ω n) = ⟨0, P.unit⟩ := sigma_elemBasis_zero s.swap

lemma elemBasis_zero (s : P.PrimSplit ρ) :
    elemBasis s 0 = P.castΩ (Nat.zero_mul ρ.val.1).symm P.unit :=
  (eq_elemBasis_of_isPurePrim s
    (by rw [P.sigma_castΩ_eq ⟨0, P.unit⟩ (Nat.zero_mul ρ.val.1)]; exact P.isPurePrim_unit ρ)
    (by rw [P.sigma_castΩ_eq ⟨0, P.unit⟩ (Nat.zero_mul ρ.val.1), ofBasis_unit]
        exact P.adj_ofBasis_unit (by dsimp; have := ρ.property.1; omega))).symm

lemma compBasis_zero (s : P.PrimSplit ρ) :
    compBasis s 0 = P.castΩ (Nat.zero_mul ρ.val.1).symm P.unit :=
  elemBasis_zero s.swap

@[simp, grind =] lemma sigma_elemBasis_one (s : P.PrimSplit ρ) :
    (⟨1 * ρ.val.1, elemBasis s 1⟩ : Σ n, P.Ω n) = ρ.val :=
  eq_self_of_isPurePrim_of_deg_eq (isPurePrim_elemBasis s 1) (Nat.one_mul ρ.val.1)

@[simp, grind =] lemma sigma_compBasis_one (s : P.PrimSplit ρ) :
    (⟨1 * ρ.val.1, compBasis s 1⟩ : Σ n, P.Ω n) = ρ.val := sigma_elemBasis_one s.swap

lemma elemBasis_one (s : P.PrimSplit ρ) :
    elemBasis s 1 = P.castΩ (Nat.one_mul ρ.val.1).symm ρ.val.2 :=
  (eq_elemBasis_of_isPurePrim s
    (by rw [P.sigma_castΩ_eq ρ.val (Nat.one_mul ρ.val.1)]; exact P.isPurePrim_self ρ)
    (by rw [P.sigma_castΩ_eq ρ.val (Nat.one_mul ρ.val.1)]
        exact P.adj_ofBasis_eq_zero_of_lt (by dsimp; have := ρ.property.1; omega))).symm

lemma compBasis_one (s : P.PrimSplit ρ) :
    compBasis s 1 = P.castΩ (Nat.one_mul ρ.val.1).symm ρ.val.2 :=
  elemBasis_one s.swap

@[simp, grind =] lemma elemBasis_two (s : P.PrimSplit ρ) : elemBasis s 2 = s.α :=
  (exists_genChain s).choose_spec.1

@[simp, grind =] lemma compBasis_two (s : P.PrimSplit ρ) : compBasis s 2 = s.β :=
  elemBasis_two s.swap

@[simp, grind =] lemma elemGen_zero (s : P.PrimSplit ρ) : elemGen s 0 = 1 := by
  rw [elemGen_def, sigma_elemBasis_zero, ofBasis_unit]

@[simp, grind =] lemma compGen_zero (s : P.PrimSplit ρ) : compGen s 0 = 1 := elemGen_zero s.swap

@[simp, grind =] lemma elemGen_one (s : P.PrimSplit ρ) : elemGen s 1 = P.ofBasis ρ.val := by
  rw [elemGen_def, sigma_elemBasis_one]

@[simp, grind =] lemma compGen_one (s : P.PrimSplit ρ) : compGen s 1 = P.ofBasis ρ.val :=
  elemGen_one s.swap

lemma elemGen_two (s : P.PrimSplit ρ) : elemGen s 2 = P.ofBasis ⟨2 * ρ.val.1, s.α⟩ := by
  rw [elemGen_def, elemBasis_two]

lemma compGen_two (s : P.PrimSplit ρ) : compGen s 2 = P.ofBasis ⟨2 * ρ.val.1, s.β⟩ := by
  rw [compGen_def, compBasis_two]

/-- Action of $\mathrm{adj}(e_\rho)$ on the elementary generator chain:
$\mathrm{adj}(e_\rho)(e_{k+1}(\rho)) = e_k(\rho)$. -/
theorem adj_ofBasis_elemGen_succ (s : P.PrimSplit ρ) (k : ℕ) :
    P.adj (P.ofBasis ρ.val) (elemGen s (k + 1)) = elemGen s k :=
  (exists_genChain s).choose_spec.2.2.1 k

/-- Action of $\mathrm{adj}(e_\rho)$ on the complete generator chain:
$\mathrm{adj}(e_\rho)(h_{k+1}(\rho)) = h_k(\rho)$. -/
theorem adj_ofBasis_compGen_succ (s : P.PrimSplit ρ) (k : ℕ) :
    P.adj (P.ofBasis ρ.val) (compGen s (k + 1)) = compGen s k := adj_ofBasis_elemGen_succ s.swap k

/-- Existence and uniqueness of the full elementary pure-$\rho$ generator chain
$(\varepsilon_k)_{k \ge 0}$ annihilated by $\mathrm{adj}(e_\beta)$. -/
theorem existsUnique_elemBasis_chain (s : P.PrimSplit ρ) :
    ∃! ε : ∀ k : ℕ, P.Ω (k * ρ.val.1), (∀ k, P.IsPurePrim ρ ⟨k * ρ.val.1, ε k⟩) ∧
      (∀ k, P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ⟨k * ρ.val.1, ε k⟩) = 0) :=
  ⟨elemBasis s, ⟨isPurePrim_elemBasis s, adj_β_elemGen s⟩,
    fun _ ⟨hp, hβ⟩ ↦ funext fun k ↦ eq_elemBasis_of_isPurePrim s (hp k) (hβ k)⟩

/-- Existence and uniqueness of the full complete pure-$\rho$ generator chain
$(\eta_k)_{k \ge 0}$ annihilated by $\mathrm{adj}(e_\alpha)$. -/
theorem existsUnique_compBasis_chain (s : P.PrimSplit ρ) :
    ∃! η : ∀ k : ℕ, P.Ω (k * ρ.val.1), (∀ k, P.IsPurePrim ρ ⟨k * ρ.val.1, η k⟩) ∧
      (∀ k, P.adj (P.ofBasis ⟨2 * ρ.val.1, s.α⟩) (P.ofBasis ⟨k * ρ.val.1, η k⟩) = 0) :=
  existsUnique_elemBasis_chain s.swap

end GeneratorChains

/-! ### Divided-power comultiplication and alternating generating-function identity -/

section DividedPower

variable {P : PSHAlgebra} {ρ : P.Primitive}

/-- Divided-power adjoint shift on elementary generators:
$\mathrm{adj}(e_a(\rho))(e_c(\rho)) = e_{c - a}(\rho)$ for $a \le c$, and $0$ otherwise. -/
theorem adj_elemGen_elemGen (s : P.PrimSplit ρ) (a c : ℕ) :
    P.adj (elemGen s a) (elemGen s c) = if a ≤ c then elemGen s (c - a) else 0 := by
  by_cases hac : a ≤ c
  · rw [ite_eq_left hac]
    have hcoeff : ∀ b : ℕ, P.adj (elemGen s a) (elemGen s (a + b)) = elemGen s b := by
      intro b; induction b with
      | zero => rw [Nat.add_zero, elemGen_def, adj_ofBasis_self, elemGen_zero]
      | succ b ih =>
        set z := P.adj (elemGen s a) (elemGen s (a + (b + 1)))
        have hpos : IsPos z := isPos_adj (P.isPos_ofBasis _) (P.isPos_ofBasis _)
        have hρ_act : P.adj (P.ofBasis ρ.val) z = elemGen s b := by
          simp only [z]
          rw [adj_comm, show a + (b + 1) = (a + b) + 1 by omega, adj_ofBasis_elemGen_succ, ih]
        have hsupp_sub :
            ∀ η ∈ z.support, η = ⟨(b + 1) * ρ.val.1, elemBasis s (b + 1)⟩ := fun η hη ↦ by
          have h1 := add_deg_eq_of_mem_support_adj hη; dsimp only at h1
          have hη_deg : η.1 = (b + 1) * ρ.val.1 := by rw [add_mul] at h1; nlinarith [ρ.property.1]
          have hη_p := (P.isPurePrim_def ρ _).mpr <| P.isSupportedOn_of_mem_support_adj
            ((P.isPurePrim_def ρ _).mp (isPurePrim_elemBasis s (a + (b + 1)))) hη
          have hη_β := adj_eq_zero_of_le_of_isPos (P.isPos_ofBasis _) (P.isPos_ofBasis η)
            (isPos_sub_ofBasis_of_mem_support hpos hη)
            (by simp only [z]; rw [adj_comm, adj_β_elemGen, map_zero])
          exact sigma_eq_elemBasis_of_isPurePrim s hη_p hη_deg hη_β
        let target : Σ n, P.Ω n := ⟨(b + 1) * ρ.val.1, elemBasis s (b + 1)⟩
        have hexpr : z = z target • elemGen s (b + 1) := by
          conv_lhs => rw [eq_sum_support z]
          rw [elemGen_def]
          by_cases hmem : target ∈ z.support
          · exact Finset.sum_eq_single target
              (fun η _ hne ↦ absurd (hsupp_sub η ‹_›) hne) (fun h ↦ absurd hmem h)
          · rw [Finsupp.notMem_support_iff.mp hmem, zero_zsmul]
            exact Finset.sum_eq_zero fun η hη ↦
              absurd (by simpa only [target, ← hsupp_sub η hη] using hη) hmem
        rw [hexpr, map_zsmul, adj_ofBasis_elemGen_succ] at hρ_act
        have hc1 := congrArg (fun u : P.Carrier ↦ u ⟨b * ρ.val.1, elemBasis s b⟩) hρ_act
        rw [smul_apply, elemGen_def, ofBasis_apply, ite_eq_left rfl, smul_eq_mul,
          mul_one] at hc1
        rw [hexpr, hc1, one_zsmul]
    conv_lhs => rw [(Nat.add_sub_of_le hac).symm]
    exact hcoeff (c - a)
  · rw [ite_eq_right hac, elemGen_def, elemGen_def]
    exact P.adj_ofBasis_eq_zero_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) ρ.property.1)

/-- Divided-power adjoint shift on complete generators:
$\mathrm{adj}(h_a(\rho))(h_c(\rho)) = h_{c - a}(\rho)$ for $a \le c$, and $0$ otherwise. -/
theorem adj_compGen_compGen (s : P.PrimSplit ρ) (a c : ℕ) :
    P.adj (compGen s a) (compGen s c) = if a ≤ c then compGen s (c - a) else 0 :=
  adj_elemGen_elemGen s.swap a c

/-- Divided-power Hopf comultiplication law for elementary generators:
$\mathrm{adj}(e_n(\rho))(x y) = \sum_{k=0}^{n} \mathrm{adj}(e_k(\rho))(x)\,
\mathrm{adj}(e_{n-k}(\rho))(y)$. -/
theorem adj_elemGen_mul (s : P.PrimSplit ρ) (n : ℕ) (x y : P.Carrier) :
    P.adj (elemGen s n) (x * y) =
      ∑ k ∈ Finset.range (n + 1), P.adj (elemGen s k) x * P.adj (elemGen s (n - k)) y := by
  rw [elemGen_def, P.adj_ofBasis_mul ⟨n * ρ.val.1, elemBasis s n⟩ x y]
  have hterm : ∀ j ∈ Finset.range (n * ρ.val.1 + 1),
      ∑ α₁ : P.Ω j, ∑ α₃ : P.Ω (n * ρ.val.1 - j),
        (P.structConst ⟨j, α₁⟩ ⟨n * ρ.val.1 - j, α₃⟩ ⟨n * ρ.val.1, elemBasis s n⟩ : ℤ) •
          (P.adj (P.ofBasis ⟨j, α₁⟩) x * P.adj (P.ofBasis ⟨n * ρ.val.1 - j, α₃⟩) y) =
      if ρ.val.1 ∣ j then
        P.adj (elemGen s (j / ρ.val.1)) x * P.adj (elemGen s (n - j / ρ.val.1)) y
      else 0 := by
    intro j hj; rw [Finset.mem_range] at hj; by_cases hdvd : ρ.val.1 ∣ j
    · rw [ite_eq_left hdvd]; set k := j / ρ.val.1
      have hjk : j = k * ρ.val.1 := (Nat.div_mul_cancel hdvd).symm
      have hkn : k ≤ n := by nlinarith [ρ.property.1]
      have hsub_eq : n * ρ.val.1 - j = (n - k) * ρ.val.1 := by rw [hjk, Nat.sub_mul]
      have huniq_pair : ∀ (α₁ : P.Ω j) (α₃ : P.Ω (n * ρ.val.1 - j)),
          P.structConst ⟨j, α₁⟩ ⟨n * ρ.val.1 - j, α₃⟩ ⟨n * ρ.val.1, elemBasis s n⟩ ≠ 0 →
          (⟨j, α₁⟩ : Σ m, P.Ω m) = ⟨k * ρ.val.1, elemBasis s k⟩ ∧
            (⟨n * ρ.val.1 - j, α₃⟩ : Σ m, P.Ω m) = ⟨(n - k) * ρ.val.1, elemBasis s (n - k)⟩ := by
        intro α₁ α₃ hne
        have hp1 := (P.isPurePrim_def ρ _).mpr <| P.isSupportedOn_left_of_structConst_ne_zero
          ((P.isPurePrim_def ρ _).mp (isPurePrim_elemBasis s n)) hne
        have hp3 := (P.isPurePrim_def ρ _).mpr <| P.isSupportedOn_right_of_structConst_ne_zero
          ((P.isPurePrim_def ρ _).mp (isPurePrim_elemBasis s n)) hne
        have hmem1 : (⟨j, α₁⟩ : Σ m, P.Ω m) ∈
            (P.adj (P.ofBasis ⟨n * ρ.val.1 - j, α₃⟩) (elemGen s n)).support := by
          rw [elemGen_def, Finsupp.mem_support_iff, adj_ofBasis_apply, structConst_comm]
          exact Nat.cast_ne_zero.mpr hne
        have hmem3 : (⟨n * ρ.val.1 - j, α₃⟩ : Σ m, P.Ω m) ∈
            (P.adj (P.ofBasis ⟨j, α₁⟩) (elemGen s n)).support := by
          rw [elemGen_def, Finsupp.mem_support_iff, adj_ofBasis_apply]
          exact Nat.cast_ne_zero.mpr hne
        have hq1 : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ⟨j, α₁⟩) = 0 :=
          adj_eq_zero_of_le_of_isPos (P.isPos_ofBasis _) (P.isPos_ofBasis _)
            (isPos_sub_ofBasis_of_mem_support
              (isPos_adj (P.isPos_ofBasis _) (P.isPos_ofBasis _)) hmem1)
            (by rw [adj_comm, ← elemGen_def, adj_β_elemGen, map_zero])
        have hq3 : P.adj (P.ofBasis ⟨2 * ρ.val.1, s.β⟩) (P.ofBasis ⟨n * ρ.val.1 - j, α₃⟩) = 0 :=
          adj_eq_zero_of_le_of_isPos (P.isPos_ofBasis _) (P.isPos_ofBasis _)
            (isPos_sub_ofBasis_of_mem_support
              (isPos_adj (P.isPos_ofBasis _) (P.isPos_ofBasis _)) hmem3)
            (by rw [adj_comm, ← elemGen_def, adj_β_elemGen, map_zero])
        exact ⟨sigma_eq_elemBasis_of_isPurePrim s hp1 hjk hq1,
          sigma_eq_elemBasis_of_isPurePrim s hp3 hsub_eq hq3⟩
      have hcast1 := P.sigma_castΩ_eq ⟨k * ρ.val.1, elemBasis s k⟩ hjk
      have hcast3 := P.sigma_castΩ_eq ⟨(n - k) * ρ.val.1, elemBasis s (n - k)⟩ hsub_eq
      rw [Finset.sum_eq_single (P.castΩ hjk.symm (elemBasis s k))]
      · rw [Finset.sum_eq_single (P.castΩ hsub_eq.symm (elemBasis s (n - k)))]
        · rw [hcast1, hcast3]
          have hsc : P.structConst ⟨k * ρ.val.1, elemBasis s k⟩
              ⟨(n - k) * ρ.val.1, elemBasis s (n - k)⟩ ⟨n * ρ.val.1, elemBasis s n⟩ = 1 := by
            have h1 := congrArg (fun z : P.Carrier ↦ z ⟨(n - k) * ρ.val.1, elemBasis s (n - k)⟩)
              (adj_elemGen_elemGen s k n)
            rw [ite_eq_left hkn, elemGen_def, elemGen_def, elemGen_def, adj_ofBasis_apply,
              ofBasis_apply, ite_eq_left rfl] at h1; exact_mod_cast h1
          rw [hsc, Nat.cast_one, one_zsmul, elemGen_def, elemGen_def]
        · intro α₃ _ hne3
          by_cases hc : P.structConst ⟨j, P.castΩ hjk.symm (elemBasis s k)⟩
              ⟨n * ρ.val.1 - j, α₃⟩ ⟨n * ρ.val.1, elemBasis s n⟩ = 0
          · rw [hc, Nat.cast_zero, zero_zsmul]
          · exact absurd (eq_of_heq (Sigma.mk.inj ((huniq_pair _ α₃ hc).2.trans hcast3.symm)).2)
              hne3
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro α₁ _ hne1; refine Finset.sum_eq_zero fun α₃ _ ↦ ?_
        by_cases hc : P.structConst ⟨j, α₁⟩ ⟨n * ρ.val.1 - j, α₃⟩ ⟨n * ρ.val.1, elemBasis s n⟩ = 0
        · rw [hc, Nat.cast_zero, zero_zsmul]
        · exact absurd (eq_of_heq (Sigma.mk.inj ((huniq_pair α₁ α₃ hc).1.trans hcast1.symm)).2)
            hne1
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hdvd]
      refine Finset.sum_eq_zero fun α₁ _ ↦ Finset.sum_eq_zero fun α₃ _ ↦ ?_
      by_cases hc : P.structConst ⟨j, α₁⟩ ⟨n * ρ.val.1 - j, α₃⟩ ⟨n * ρ.val.1, elemBasis s n⟩ = 0
      · rw [hc, Nat.cast_zero, zero_zsmul]
      · exact absurd (dvd_deg_of_isPurePrim <| (P.isPurePrim_def ρ _).mpr <|
          P.isSupportedOn_left_of_structConst_ne_zero
            ((P.isPurePrim_def ρ _).mp (isPurePrim_elemBasis s n)) hc) hdvd
  dsimp only; rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]; symm
  refine Finset.sum_bij (fun k _ ↦ k * ρ.val.1)
    (fun k hk ↦ by
      rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by nlinarith [ρ.property.1], dvd_mul_left _ _⟩)
    (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right ρ.property.1 heq)
    (fun j hj ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hj
      have hmul := Nat.div_mul_cancel hj.2
      exact ⟨j / ρ.val.1, Finset.mem_range.mpr (by nlinarith [ρ.property.1]), hmul⟩)
    (fun k _ ↦ by rw [Nat.mul_div_cancel k ρ.property.1])

/-- Divided-power Hopf comultiplication law for complete generators:
$\mathrm{adj}(h_n(\rho))(x y) = \sum_{k=0}^{n} \mathrm{adj}(h_k(\rho))(x)\,
\mathrm{adj}(h_{n-k}(\rho))(y)$. -/
theorem adj_compGen_mul (s : P.PrimSplit ρ) (n : ℕ) (x y : P.Carrier) :
    P.adj (compGen s n) (x * y) =
      ∑ k ∈ Finset.range (n + 1), P.adj (compGen s k) x * P.adj (compGen s (n - k)) y :=
  adj_elemGen_mul s.swap n x y

/-- Cross-adjoint action of complete generators on elementary generators: trivial at $a = 0$,
shifts degree by $1$ at $a = 1$, and vanishes for $a \ge 2$. -/
theorem adj_compGen_elemGen (s : P.PrimSplit ρ) (a c : ℕ) :
    P.adj (compGen s a) (elemGen s c) =
      if a = 0 then elemGen s c else if a = 1 ∧ 1 ≤ c then elemGen s (c - 1) else 0 := by
  rcases a with _ | _ | a
  · simp
  · rcases c with _ | c
    · rw [ite_eq_right (by omega : 0 + 1 ≠ 0), ite_eq_right (by omega : ¬ (0 + 1 = 1 ∧ 1 ≤ 0)),
        zero_add, compGen_one, elemGen_zero]
      exact P.adj_ofBasis_unit ρ.property.1
    · rw [ite_eq_right (by omega : 0 + 1 ≠ 0), ite_eq_left (by omega : 0 + 1 = 1 ∧ 1 ≤ c + 1),
        Nat.add_sub_cancel, zero_add, compGen_one]
      exact adj_ofBasis_elemGen_succ s c
  · rw [ite_eq_right (by omega : a + 1 + 1 ≠ 0),
      ite_eq_right (by omega : ¬ (a + 1 + 1 = 1 ∧ 1 ≤ c))]
    have hmul : P.inner (compGen s 2 * compGen s a) (compGen s (a + 2)) = 1 := by
      rw [inner_comm, ← inner_adj, adj_compGen_compGen, ite_eq_left (by omega : 2 ≤ a + 2),
        show a + 2 - 2 = a by omega, compGen_def, inner_ofBasis_ofBasis, ite_eq_left rfl]
    have hmem : (⟨(a + 2) * ρ.val.1, compBasis s (a + 2)⟩ : Σ n, P.Ω n) ∈
        (compGen s 2 * compGen s a).support := by
      rw [Finsupp.mem_support_iff, ← inner_ofBasis_right, ← compGen_def]; omega
    have hsub := isPos_sub_ofBasis_of_mem_support
      (isPos_mul (P.isPos_ofBasis _) (P.isPos_ofBasis _)) hmem
    have hzero : P.adj (compGen s 2 * compGen s a) (elemGen s c) = 0 := by
      rw [adj_mul, compGen_two, adj_β_elemGen, map_zero]
    exact adj_eq_zero_of_adj_le_zero (P.isPos_ofBasis _) hsub (P.isPos_ofBasis _) hzero

/-- Cross-adjoint action of elementary generators on complete generators: trivial at $a = 0$,
shifts degree by $1$ at $a = 1$, and vanishes for $a \ge 2$. -/
theorem adj_elemGen_compGen (s : P.PrimSplit ρ) (a c : ℕ) :
    P.adj (elemGen s a) (compGen s c) =
      if a = 0 then compGen s c else if a = 1 ∧ 1 ≤ c then compGen s (c - 1) else 0 :=
  adj_compGen_elemGen s.swap a c

/-- Every elementary generator $e_a(\rho)$ of index $a \ge 2$ annihilates every complete generator
$h_c(\rho)$ under `P.adj`. -/
theorem adj_elemGen_compGen_of_two_le (s : P.PrimSplit ρ) {a : ℕ} (ha : 2 ≤ a) (c : ℕ) :
    P.adj (elemGen s a) (compGen s c) = 0 := by
  rw [adj_elemGen_compGen, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Every complete generator $h_a(\rho)$ of index $a \ge 2$ annihilates every elementary generator
$e_c(\rho)$ under `P.adj`. -/
theorem adj_compGen_elemGen_of_two_le (s : P.PrimSplit ρ) {a : ℕ} (ha : 2 ≤ a) (c : ℕ) :
    P.adj (compGen s a) (elemGen s c) = 0 := adj_elemGen_compGen_of_two_le s.swap ha c

private lemma adj_elemGen_altSum_eq_zero (s : P.PrimSplit ρ) {m k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ m) :
    P.adj (elemGen s k)
      (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i • (elemGen s i * compGen s (m - i))) = 0 := by
  let alt (r : ℕ) : P.Carrier :=
    ∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ i • (elemGen s i * compGen s (r - i))
  change P.adj (elemGen s k) (alt m) = 0
  simp only [alt, map_sum, map_zsmul, adj_elemGen_mul, Finset.smul_sum]; rw [Finset.sum_comm]
  have hj_eval : ∀ j ∈ Finset.range (k + 1),
      ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i •
          (P.adj (elemGen s j) (elemGen s i) * P.adj (elemGen s (k - j)) (compGen s (m - i))) =
      (if j = k then (-1 : ℤ) ^ k • alt (m - k) else 0) +
      (if j + 1 = k then (-1 : ℤ) ^ (k - 1) • alt (m - k) else 0) := by
    intro j hj; rw [Finset.mem_range] at hj; by_cases hjk : j = k
    · subst hjk
      rw [ite_eq_left rfl, ite_eq_right (by omega : j + 1 ≠ j), add_zero, Nat.sub_self,
        elemGen_zero, Finset.smul_sum]
      simp_rw [adj_one, adj_elemGen_elemGen]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1)) (fun i ↦ j ≤ i)]
      have hdrop : ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬ j ≤ i),
          (-1 : ℤ) ^ i • ((if j ≤ i then elemGen s (i - j) else 0) * compGen s (m - i)) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [ite_eq_right (Finset.mem_filter.mp hi).2, zero_mul, smul_zero]
      rw [hdrop, add_zero]; symm
      refine Finset.sum_bij (fun r _ ↦ j + r)
        (fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega), by omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hi
          exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun r hr ↦ by
          have := Finset.mem_range.mp hr
          rw [ite_eq_left (by omega : j ≤ j + r), show j + r - j = r by omega,
            show m - (j + r) = m - j - r by omega, pow_add, mul_smul])
    · by_cases hjk1 : j + 1 = k
      · rw [ite_eq_right hjk, ite_eq_left hjk1, zero_add, show k - j = 1 by omega,
          show k - 1 = j by omega, Finset.smul_sum]
        simp_rw [adj_elemGen_elemGen, adj_elemGen_compGen, ite_eq_right (by omega : (1 : ℕ) ≠ 0),
          true_and]
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (m + 1))
          (fun i ↦ j ≤ i ∧ i < m)]
        have hdrop : ∑ i ∈ (Finset.range (m + 1)).filter (fun i ↦ ¬ (j ≤ i ∧ i < m)),
            (-1 : ℤ) ^ i • ((if j ≤ i then elemGen s (i - j) else 0) *
              (if 1 ≤ m - i then compGen s (m - i - 1) else 0)) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hi; by_cases hji : j ≤ i
            · rw [ite_eq_right (by omega : ¬ 1 ≤ m - i), mul_zero, smul_zero]
            · rw [ite_eq_right hji, zero_mul, smul_zero]
        rw [hdrop, add_zero]; symm
        refine Finset.sum_bij (fun r _ ↦ j + r)
          (fun r hr ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
              by have := Finset.mem_range.mp hr; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ by
            rw [Finset.mem_filter, Finset.mem_range] at hi
            exact ⟨i - j, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun r hr ↦ by
            have := Finset.mem_range.mp hr
            rw [ite_eq_left (by omega : j ≤ j + r), ite_eq_left (by omega : 1 ≤ m - (j + r)),
              show j + r - j = r by omega, show m - (j + r) - 1 = m - k - r by omega, pow_add,
              mul_smul])
      · rw [ite_eq_right hjk, ite_eq_right hjk1, add_zero]
        exact Finset.sum_eq_zero fun i _ ↦ by
          rw [adj_elemGen_compGen_of_two_le s (by omega : 2 ≤ k - j), mul_zero, smul_zero]
  rw [Finset.sum_congr rfl hj_eval, Finset.sum_add_distrib]
  have hs1 : ∑ j ∈ Finset.range (k + 1), (if j = k then (-1 : ℤ) ^ k • alt (m - k) else 0) =
      (-1 : ℤ) ^ k • alt (m - k) := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self k))]
  have hs2 : ∑ j ∈ Finset.range (k + 1),
      (if j + 1 = k then (-1 : ℤ) ^ (k - 1) • alt (m - k) else 0) =
      (-1 : ℤ) ^ (k - 1) • alt (m - k) := by
    rw [Finset.sum_eq_single (k - 1) (fun j _ hne ↦ ite_eq_right fun h ↦ hne (by omega))
      (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left (by omega)]
  rw [hs1, hs2, ← add_smul, show (-1 : ℤ) ^ k = -(-1 : ℤ) ^ (k - 1) by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    ring, neg_add_cancel, zero_smul]

/-- Alternating generating-function identity for the elementary and complete generators of $\rho$:
$\sum_{i=0}^{n} (-1)^i e_i(\rho) h_{n-i}(\rho) = \delta_{n, 0} \cdot 1$. -/
theorem sum_alternating_elemGen_mul_compGen (s : P.PrimSplit ρ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i • (elemGen s i * compGen s (n - i)) =
      if n = 0 then 1 else 0 := by
  rcases n with _ | n
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    set S : P.Carrier :=
      ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i • (elemGen s i * compGen s (n + 1 - i))
    have hS_swap : S = (-1 : ℤ) ^ (n + 1) •
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j • (elemGen s.swap j * compGen s.swap (n + 1 - j)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_nbij' (fun i ↦ n + 1 - i) (fun j ↦ n + 1 - j)
        (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun i hi ↦ by have := Finset.mem_range.mp hi; omega)
        (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
        (fun i hi ↦ by
          have hi' := Finset.mem_range.mp hi
          rw [elemGen_swap, compGen_swap, show n + 1 - (n + 1 - i) = i by omega, mul_comm,
            smul_smul, ← pow_add]; congr 1
          rw [show (-1 : ℤ) ^ (n + 1 + (n + 1 - i)) = (-1 : ℤ) ^ (i + 2 * (n + 1 - i)) by
            congr 1; omega, pow_add, pow_mul, neg_one_sq, one_pow, mul_one])
    have hadj_h : P.adj (compGen s (n + 1)) S = 0 := by
      rw [hS_swap, map_zsmul, ← elemGen_swap,
        adj_elemGen_altSum_eq_zero s.swap (by omega : 1 ≤ n + 1) le_rfl, smul_zero]
    rw [← inner_self_eq_zero_iff]
    conv_lhs => rw [show P.inner S S = ∑ i ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ i * P.inner (compGen s (n + 1 - i)) (P.adj (elemGen s i) S) by
      conv_lhs => arg 1; rw [show S = ∑ i ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ i • (elemGen s i * compGen s (n + 1 - i)) from rfl]
      rw [inner_sum_left]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_zsmul_left, inner_comm, ← inner_adj, inner_comm]]
    rw [Finset.sum_eq_single 0]
    · rw [pow_zero, one_mul, Nat.sub_zero, elemGen_zero, adj_one,
        show compGen s (n + 1) = compGen s (n + 1) * 1 by rw [mul_one], inner_comm, ← inner_adj,
        hadj_h, map_zero, AddMonoidHom.zero_apply]
    · intro i hi _; rw [Finset.mem_range] at hi
      rw [adj_elemGen_altSum_eq_zero s (by omega) (by omega), map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

end DividedPower

end RepresentationTheory.PSHAlgebra
