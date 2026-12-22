module

public import PaperLib.GroupTheory.AsymptoticRigidity.Nilprogression
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Breuillard–Green–Tao Coset Nilprogressions and Virtually Nilpotent Envelopes

Foundations (under standard Lean axioms) for the Breuillard–Green–Tao structure and virtually
nilpotent envelope
properties of finite $K$-approximate subgroups in arbitrary ambient groups: the coset
nilprogression classification predicate (`Group.BreuillardGreenTaoCosetNilprogression`), the
unconditional $K = 1$ case (`Group.exists_cosetNilprogression_of_isApproximateSubgroup_one`),
virtually nilpotent $(r, s, M)$-envelopes (`Group.IsVirtuallyNilpotentEnvelope`,
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope`), the unconditional normalizer-preimage envelope
construction (`Group.CosetNilprogression.envelopeSubgroup`,
`Group.CosetNilprogression.envelopeQuotientEquiv`,
`Group.exists_isVirtuallyNilpotentEnvelope_of_isCosetNilprogressionInNormalForm`), the (Lean with
standard axioms) implication from coset nilprogressions to virtually nilpotent envelopes, and
`[Nontrivial]`
separation witnesses.

## Main declarations

* `Group.BreuillardGreenTaoCosetNilprogression`, `Group.inv_mul_ncard_le_of_subset_mul`,
  `Group.inv_mul_ncard_le_of_isCosetNilprogressionInNormalForm`,
  `Group.cosetNilprogressionOfSubgroup`, `Group.isInNormalForm_cosetNilprogressionOfSubgroup`,
  `Group.isCosetNilprogressionInNormalForm_coe_subgroup`,
  `Group.exists_cosetNilprogression_of_isApproximateSubgroup_one`.
* `Group.IsVirtuallyNilpotentEnvelope`, `Group.image_quotientGroup_mk_mul_coe`,
  `Group.IsVirtuallyNilpotentEnvelope.mono`, `Group.BreuillardGreenTaoVirtualNilpotentEnvelope`,
  `Group.exists_isVirtuallyNilpotentEnvelope_of_isApproximateSubgroup_one`,
  `Group.CosetNilprogression.envelopeSubgroup`, `Group.CosetNilprogression.envelopeNormalPart`,
  `Group.CosetNilprogression.envelopeQuotientHom`,
  `Group.CosetNilprogression.envelopeQuotientEquiv`,
  `Group.exists_isVirtuallyNilpotentEnvelope_of_isCosetNilprogressionInNormalForm`,
  `Group.exists_isVirtuallyNilpotentEnvelope_of_breuillardGreenTaoCosetNilprogression`,
  `Group.breuillardGreenTaoVirtualNilpotentEnvelope_of_cosetNilprogression`,
  `Group.exists_isVirtuallyNilpotentEnvelope_intCosetNilprogressionWitness`,
  `Group.not_isVirtuallyNilpotentEnvelope_perm_fin_three`.
-/

@[expose] public section

open Set
open scoped Pointwise commutatorElement

/-! ### The Breuillard–Green–Tao Coset Nilprogression Property -/

namespace Group
section CosetNilprogressionTheorem

/-- The **Breuillard–Green–Tao Coset Nilprogression Property** in universe `u`: for every real
parameter $K \ge 1$, there exist constants $C_{\mathrm{cov}} \ge 1$, $C_{\mathrm{nf}} \ge 1$, and
integers $R, S \in \mathbb{N}$ depending solely on $K$ with $S \le 6 \lfloor \log_2 K \rfloor + 6$
such that for every group $G$ in universe `u` and every finite $K$-approximate subgroup
$A \subseteq G$, there exist a finite subset $X \subseteq A^4$, a subset $P \subseteq G$, and
integers $r \le R$, $s \le S$ such that $P$ is a coset nilprogression of rank $r$ and step $s$ in
$C_{\mathrm{nf}}$-normal form, $P \subseteq A^4$, $|X| \le C_{\mathrm{cov}}$, and
$A \subseteq X \cdot P$. -/
def BreuillardGreenTaoCosetNilprogression.{u} : Prop :=
  ∀ {K : ℝ}, 1 ≤ K →
    ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
      (S : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
      ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
        ∃ (X P : Set G) (r s : ℕ),
          X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
          P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ A ⊆ X * P

/-- Unfolding identity for `Group.BreuillardGreenTaoCosetNilprogression`. -/
theorem breuillardGreenTaoCosetNilprogression_def.{u} :
    BreuillardGreenTaoCosetNilprogression.{u} =
      (∀ {K : ℝ}, 1 ≤ K →
        ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
          (S : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
          ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
            ∃ (X P : Set G) (r s : ℕ),
              X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
              P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ A ⊆ X * P) := rfl

/-- Characterization of `Group.BreuillardGreenTaoCosetNilprogression` in universe `u`. -/
@[simp, grind =] theorem breuillardGreenTaoCosetNilprogression_iff.{u} :
    BreuillardGreenTaoCosetNilprogression.{u} ↔
      ∀ {K : ℝ}, 1 ≤ K →
        ∃ (Ccov Cnf : ℝ) (R S : ℕ), 1 ≤ Ccov ∧ 1 ≤ Cnf ∧
          (S : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
          ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
            ∃ (X P : Set G) (r s : ℕ),
              X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ R ∧ s ≤ S ∧ IsCosetNilprogressionInNormalForm P r s Cnf ∧
              P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ Ccov ∧ A ⊆ X * P := Iff.rfl

section AmbientGroup
variable {G : Type*} [Group G]

/-- Lower cardinality bound under bounded-translate covering: if $A \subseteq X \cdot P$ with
$X, P$ finite and $|X| \le C_{\mathrm{cov}}$ ($C_{\mathrm{cov}} > 0$), then
$C_{\mathrm{cov}}^{-1} |A| \le |P|$. -/
theorem inv_mul_ncard_le_of_subset_mul {A X P : Set G} {Ccov : ℝ} (hC : 0 < Ccov) (hX : X.Finite)
    (hP : P.Finite) (hcard : (X.ncard : ℝ) ≤ Ccov) (hcov : A ⊆ X * P) :
    Ccov⁻¹ * (A.ncard : ℝ) ≤ (P.ncard : ℝ) := by
  classical
  let FX : Finset G := hX.toFinset
  let FP : Finset G := hP.toFinset
  have hncard_le : A.ncard ≤ X.ncard * P.ncard := by
    calc A.ncard ≤ (X * P).ncard := Set.ncard_le_ncard hcov (hX.mul hP)
      _ = ((FX * FP : Finset G) : Set G).ncard := by
          rw [Finset.coe_mul, hX.coe_toFinset, hP.coe_toFinset]
      _ ≤ FX.card * FP.card := by rw [Set.ncard_coe_finset]; exact Finset.card_mul_le
      _ = X.ncard * P.ncard := by
          rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset, hX.coe_toFinset, hP.coe_toFinset]
  refine (inv_mul_le_iff₀ hC).mpr ?_
  calc (A.ncard : ℝ) ≤ (X.ncard : ℝ) * (P.ncard : ℝ) := by exact_mod_cast hncard_le
    _ ≤ Ccov * (P.ncard : ℝ) := mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)

/-- Lower cardinality bound $|P| \ge C_{\mathrm{cov}}^{-1} |A|$ when $A \subseteq X \cdot P$ for a
coset nilprogression $P$ in $C_{\mathrm{nf}}$-normal form and a finite translate set $X$ of size
$|X| \le C_{\mathrm{cov}}$ ($C_{\mathrm{cov}} \ge 1$). -/
theorem inv_mul_ncard_le_of_isCosetNilprogressionInNormalForm {A X P : Set G} {r s : ℕ}
    {Cnf Ccov : ℝ} (hCcov : 1 ≤ Ccov) (hX : X.Finite)
    (hP : IsCosetNilprogressionInNormalForm P r s Cnf) (hcard : (X.ncard : ℝ) ≤ Ccov)
    (hcov : A ⊆ X * P) : Ccov⁻¹ * (A.ncard : ℝ) ≤ (P.ncard : ℝ) :=
  inv_mul_ncard_le_of_subset_mul (zero_lt_one.trans_le hCcov) hX hP.finite hcard hcov

/-- Canonical rank-$0$ `Group.CosetNilprogression` associated to a subgroup $H \le G$, with empty
generator and scale tuples over `Fin 0`. -/
def cosetNilprogressionOfSubgroup (H : Subgroup G) : CosetNilprogression G 0 where
  finitePart := H
  normalizerGen := Fin.elim0
  scale := Fin.elim0

/-- Unfolding identity for `Group.cosetNilprogressionOfSubgroup`. -/
theorem cosetNilprogressionOfSubgroup_def (H : Subgroup G) :
    cosetNilprogressionOfSubgroup H = ⟨H, Fin.elim0, Fin.elim0⟩ := rfl

/-- The finite subgroup fiber of `Group.cosetNilprogressionOfSubgroup H` is `H`. -/
@[simp, grind =] theorem finitePart_cosetNilprogressionOfSubgroup (H : Subgroup G) :
    (cosetNilprogressionOfSubgroup H).finitePart = H := rfl

/-- The generator tuple of `Group.cosetNilprogressionOfSubgroup H` is `Fin.elim0`. -/
@[simp, grind =] theorem normalizerGen_cosetNilprogressionOfSubgroup (H : Subgroup G) :
    (cosetNilprogressionOfSubgroup H).normalizerGen = Fin.elim0 := rfl

/-- The scale tuple of `Group.cosetNilprogressionOfSubgroup H` is `Fin.elim0`. -/
@[simp, grind =] theorem scale_cosetNilprogressionOfSubgroup (H : Subgroup G) :
    (cosetNilprogressionOfSubgroup H).scale = Fin.elim0 := rfl

/-- Every finite subgroup $H \le G$ defines a rank-$0$, step-$0$ coset nilprogression in $1$-normal
form via `Group.cosetNilprogressionOfSubgroup`. -/
theorem isInNormalForm_cosetNilprogressionOfSubgroup {H : Subgroup G} (hH : (H : Set G).Finite) :
    (cosetNilprogressionOfSubgroup H).IsInNormalForm 0 1 := by
  rw [CosetNilprogression.isInNormalForm_iff, Nilprogression.isInNormalForm_iff,
    Nilprogression.isStepNilprogression_iff, Nilprogression.isUpperTriangular_iff]
  refine ⟨hH, le_rfl, ⟨fun i ↦ Fin.elim0 i, ?_⟩, fun i ↦ Fin.elim0 i, ?_, ?_⟩
  · rw [isNilpotentOfStep_iff, eq_bot_iff]
    intro x _
    rw [Subgroup.mem_bot]
    have : Subsingleton (cosetNilprogressionOfSubgroup H).quotientProgression.subgroup := by
      rw [Nilprogression.subgroup_zero]; infer_instance
    exact Subsingleton.elim x 1
  · intro n₁ _ n₂ _ _; ext i; exact Fin.elim0 i
  · rw [Nilprogression.progression_zero, Set.ncard_singleton]; simp

/-- For every finite subgroup $H \le G$, its underlying set $(H : \mathrm{Set}\ G)$ is a coset
nilprogression of rank $0$ and step $0$ in $1$-normal form. -/
theorem isCosetNilprogressionInNormalForm_coe_subgroup {H : Subgroup G} (hH : (H : Set G).Finite) :
    IsCosetNilprogressionInNormalForm (H : Set G) 0 0 1 :=
  (isCosetNilprogressionInNormalForm_iff _ _ _ _).mpr
    ⟨cosetNilprogressionOfSubgroup H, isInNormalForm_cosetNilprogressionOfSubgroup hH, by simp⟩

/-- Unconditional $K = 1$ specialization of the Breuillard–Green–Tao coset nilprogression theorem:
every finite $1$-approximate subgroup $A \subseteq G$ satisfies the conclusion with uniform
constants $C_{\mathrm{cov}} = 1$, $C_{\mathrm{nf}} = 1$, $R = 0$, $S = 0$ via $X = \{1\}$ and
$P = A$. -/
theorem exists_cosetNilprogression_of_isApproximateSubgroup_one {A : Set G} (hAfin : A.Finite)
    (hA : IsApproximateSubgroup 1 A) :
    ∃ (X P : Set G) (r s : ℕ),
      X.Finite ∧ X ⊆ A ^ 4 ∧ r ≤ 0 ∧ s ≤ 0 ∧ IsCosetNilprogressionInNormalForm P r s 1 ∧
      P ⊆ A ^ 4 ∧ (X.ncard : ℝ) ≤ 1 ∧ A ⊆ X * P := by
  obtain ⟨H, rfl⟩ := isApproximateSubgroup_one.mp hA
  refine ⟨{1}, (H : Set G), 0, 0, Set.finite_singleton 1,
    Set.singleton_subset_iff.mpr (Set.one_mem_pow H.one_mem), le_rfl, le_rfl,
    isCosetNilprogressionInNormalForm_coe_subgroup hAfin,
    Set.subset_pow H.one_mem (by decide), by simp, by simp⟩

end AmbientGroup
end CosetNilprogressionTheorem

/-! ### Virtually Nilpotent Envelopes and the Normalizer-Preimage Bridge -/

section VirtuallyNilpotentEnvelopeTheorem

/-- Pointwise virtually nilpotent $(r, s, M)$-envelope condition for a subset $A \subseteq G$:
$G_0 \le \langle A \rangle$, $H \trianglelefteq G_0$ is finite with $H \subseteq A^4$, $G_0 / H$ is
generated by at most $r$ elements in $\pi_H(A^4 \cap G_0)$ and is nilpotent of step at most $s$,
and $A \subseteq Z \cdot G_0$ for a finite subset $Z \subseteq A$ with $|Z| \le M$. -/
def IsVirtuallyNilpotentEnvelope {G : Type*} [Group G] (A : Set G) (G₀ : Subgroup G)
    (H : Subgroup G₀) [H.Normal] (r s : ℕ) (M : ℝ) : Prop :=
  G₀ ≤ Subgroup.closure A ∧ (H : Set G₀).Finite ∧ Subtype.val '' (H : Set G₀) ⊆ A ^ 4 ∧
    (∃ S₀ : Set (G₀ ⧸ H), S₀.Finite ∧ S₀.ncard ≤ r ∧
      S₀ ⊆ QuotientGroup.mk' H '' ((Subtype.val : G₀ → G) ⁻¹' (A ^ 4)) ∧ Subgroup.closure S₀ = ⊤) ∧
    IsNilpotentOfStep (G₀ ⧸ H) s ∧
    ∃ Z : Set G, Z.Finite ∧ Z ⊆ A ∧ (Z.ncard : ℝ) ≤ M ∧ A ⊆ Z * (G₀ : Set G)

/-- Unfolding identity for `Group.IsVirtuallyNilpotentEnvelope`. -/
theorem isVirtuallyNilpotentEnvelope_def {G : Type*} [Group G] (A : Set G) (G₀ : Subgroup G)
    (H : Subgroup G₀) [H.Normal] (r s : ℕ) (M : ℝ) :
    IsVirtuallyNilpotentEnvelope A G₀ H r s M =
      (G₀ ≤ Subgroup.closure A ∧ (H : Set G₀).Finite ∧ Subtype.val '' (H : Set G₀) ⊆ A ^ 4 ∧
        (∃ S₀ : Set (G₀ ⧸ H), S₀.Finite ∧ S₀.ncard ≤ r ∧
          S₀ ⊆ QuotientGroup.mk' H '' ((Subtype.val : G₀ → G) ⁻¹' (A ^ 4)) ∧
          Subgroup.closure S₀ = ⊤) ∧
        IsNilpotentOfStep (G₀ ⧸ H) s ∧
        ∃ Z : Set G, Z.Finite ∧ Z ⊆ A ∧ (Z.ncard : ℝ) ≤ M ∧ A ⊆ Z * (G₀ : Set G)) := rfl

/-- Characterization of `Group.IsVirtuallyNilpotentEnvelope`. -/
@[simp, grind =] theorem isVirtuallyNilpotentEnvelope_iff {G : Type*} [Group G] (A : Set G)
    (G₀ : Subgroup G) (H : Subgroup G₀) [H.Normal] (r s : ℕ) (M : ℝ) :
    IsVirtuallyNilpotentEnvelope A G₀ H r s M ↔
      G₀ ≤ Subgroup.closure A ∧ (H : Set G₀).Finite ∧ Subtype.val '' (H : Set G₀) ⊆ A ^ 4 ∧
        (∃ S₀ : Set (G₀ ⧸ H), S₀.Finite ∧ S₀.ncard ≤ r ∧
          S₀ ⊆ QuotientGroup.mk' H '' ((Subtype.val : G₀ → G) ⁻¹' (A ^ 4)) ∧
          Subgroup.closure S₀ = ⊤) ∧
        IsNilpotentOfStep (G₀ ⧸ H) s ∧
        ∃ Z : Set G, Z.Finite ∧ Z ⊆ A ∧ (Z.ncard : ℝ) ≤ M ∧ A ⊆ Z * (G₀ : Set G) := Iff.rfl

/-- Right-coset saturation identity $((E \cdot H) / H) = E / H$ for any subset $E \subseteq G_0$
and normal subgroup $H \trianglelefteq G_0$. -/
theorem image_quotientGroup_mk_mul_coe {G₀ : Type*} [Group G₀] (H : Subgroup G₀) [H.Normal]
    (E : Set G₀) :
    QuotientGroup.mk' H '' (E * (H : Set G₀)) = QuotientGroup.mk' H '' E := by
  ext q; simp only [Set.mem_image, Set.mem_mul]
  refine ⟨?_, fun ⟨e, he, hq⟩ ↦ ⟨e * 1, ⟨e, he, 1, H.one_mem, rfl⟩, by rw [mul_one, hq]⟩⟩
  rintro ⟨_, ⟨e, he, h, hh, rfl⟩, rfl⟩
  exact ⟨e, he, by rw [map_mul, QuotientGroup.mk'_apply H h, (QuotientGroup.eq_one_iff h).mpr hh,
    mul_one]⟩

/-- Monotonicity of `Group.IsVirtuallyNilpotentEnvelope` in the generating rank bound $r$, the
nilpotency step bound $s$, and the left-translate covering bound $M$. -/
theorem IsVirtuallyNilpotentEnvelope.mono {G : Type*} [Group G] {A : Set G} {G₀ : Subgroup G}
    {H : Subgroup G₀} [H.Normal] {r₁ r₂ s₁ s₂ : ℕ} {M₁ M₂ : ℝ} (hr : r₁ ≤ r₂) (hs : s₁ ≤ s₂)
    (hM : M₁ ≤ M₂) (h : IsVirtuallyNilpotentEnvelope A G₀ H r₁ s₁ M₁) :
    IsVirtuallyNilpotentEnvelope A G₀ H r₂ s₂ M₂ := by
  rcases h with ⟨hG₀, hHfin, hHA4, ⟨S₀, hS₀fin, hS₀r, hS₀sub, hS₀top⟩, hnil,
    ⟨Z, hZfin, hZA, hZM, hcov⟩⟩
  exact ⟨hG₀, hHfin, hHA4, ⟨S₀, hS₀fin, hS₀r.trans hr, hS₀sub, hS₀top⟩, hnil.mono hs,
    ⟨Z, hZfin, hZA, hZM.trans hM, hcov⟩⟩

/-- The **Breuillard–Green–Tao Virtually Nilpotent Envelope Property** in universe `u`: for every
real parameter $K \ge 1$, there exist constants $M \ge 1$ and $s, r \in \mathbb{N}$ depending only
on $K$ with $s \le 6 \lfloor \log_2 K \rfloor + 6$ such that for every group $G$ in universe `u`
and every finite $K$-approximate subgroup $A \subseteq G$, there exist a subgroup
$G_0 \le \langle A \rangle$ and a normal subgroup $H \trianglelefteq G_0$ satisfying
`Group.IsVirtuallyNilpotentEnvelope A G₀ H r s M`. -/
def BreuillardGreenTaoVirtualNilpotentEnvelope.{u} : Prop :=
  ∀ {K : ℝ}, 1 ≤ K →
    ∃ (M : ℝ) (s r : ℕ), 1 ≤ M ∧ (s : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
      ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
        ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
          IsVirtuallyNilpotentEnvelope A G₀ H r s M

/-- Unfolding identity for `Group.BreuillardGreenTaoVirtualNilpotentEnvelope`. -/
theorem breuillardGreenTaoVirtualNilpotentEnvelope_def.{u} :
    BreuillardGreenTaoVirtualNilpotentEnvelope.{u} =
      (∀ {K : ℝ}, 1 ≤ K →
        ∃ (M : ℝ) (s r : ℕ), 1 ≤ M ∧ (s : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
          ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
            ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
              IsVirtuallyNilpotentEnvelope A G₀ H r s M) := rfl

/-- Characterization of `Group.BreuillardGreenTaoVirtualNilpotentEnvelope` in universe `u`. -/
@[simp, grind =] theorem breuillardGreenTaoVirtualNilpotentEnvelope_iff.{u} :
    BreuillardGreenTaoVirtualNilpotentEnvelope.{u} ↔
      ∀ {K : ℝ}, 1 ≤ K →
        ∃ (M : ℝ) (s r : ℕ), 1 ≤ M ∧ (s : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
          ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
            ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
              IsVirtuallyNilpotentEnvelope A G₀ H r s M := Iff.rfl

section EnvelopeConstruction
variable {G : Type*} [Group G]

/-- Unconditional $K = 1$ specialization of the Breuillard–Green–Tao virtually nilpotent envelope
theorem: every finite $1$-approximate subgroup $A \subseteq G$ admits a virtually nilpotent
envelope with uniform bounds $M = 1$, $s = 0 \le 6 \lfloor \log_2 1 \rfloor + 6$, and $r = 0$. -/
theorem exists_isVirtuallyNilpotentEnvelope_of_isApproximateSubgroup_one {A : Set G}
    (hAfin : A.Finite) (hA : IsApproximateSubgroup 1 A) :
    ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
      IsVirtuallyNilpotentEnvelope A G₀ H 0 0 1 := by
  obtain ⟨G₀, rfl⟩ := isApproximateSubgroup_one.mp hA
  have hq1 : ∀ q : G₀ ⧸ (⊤ : Subgroup G₀), q = 1 := fun q ↦
    QuotientGroup.induction_on q fun x ↦ (QuotientGroup.eq_one_iff x).mpr (Subgroup.mem_top x)
  refine ⟨G₀, ⊤, inferInstance, fun _ hx ↦ Subgroup.subset_closure hx, ?_, ?_,
    ⟨∅, Set.finite_empty, by simp, Set.empty_subset _,
      eq_top_iff.mpr fun q _ ↦ (hq1 q).symm ▸ one_mem _⟩, ?_,
    ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.mpr G₀.one_mem, by simp, by simp⟩⟩
  · exact Set.Finite.of_finite_image (hAfin.subset (by simp)) Subtype.val_injective.injOn
  · exact (Set.image_subset_range _ _).trans
      ((by simp : Set.range (Subtype.val : G₀ → G) = (G₀ : Set G)).le.trans
        (Set.subset_pow G₀.one_mem (by decide)))
  · rw [isNilpotentOfStep_iff, eq_bot_iff]
    exact fun q _ ↦ Subgroup.mem_bot.mpr (hq1 q)

/-- Envelope subgroup $G_0 = \pi_H^{-1}(\langle u_1 H, \dots, u_r H \rangle) \le N_G(H) \le G$
associated to a `Group.CosetNilprogression`. -/
def CosetNilprogression.envelopeSubgroup {r : ℕ} (D : CosetNilprogression G r) : Subgroup G :=
  (D.quotientProgression.subgroup.comap D.finitePart.normalizerQuotientMk).map
    (Subgroup.normalizer (D.finitePart : Set G)).subtype

/-- Unfolding identity for `Group.CosetNilprogression.envelopeSubgroup`. -/
theorem CosetNilprogression.envelopeSubgroup_def {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeSubgroup =
      (D.quotientProgression.subgroup.comap D.finitePart.normalizerQuotientMk).map
        (Subgroup.normalizer (D.finitePart : Set G)).subtype := rfl

/-- Membership characterization for `Group.CosetNilprogression.envelopeSubgroup`. -/
@[simp, grind =] theorem CosetNilprogression.mem_envelopeSubgroup_iff {r : ℕ}
    (D : CosetNilprogression G r) {g : G} :
    g ∈ D.envelopeSubgroup ↔
      ∃ h : g ∈ Subgroup.normalizer (D.finitePart : Set G),
        D.finitePart.normalizerQuotientMk ⟨g, h⟩ ∈ D.quotientProgression.subgroup := by
  simp [envelopeSubgroup]

/-- Normal subgroup $H_0 = H \cap G_0 \trianglelefteq G_0$ inside
`Group.CosetNilprogression.envelopeSubgroup`. -/
def CosetNilprogression.envelopeNormalPart {r : ℕ} (D : CosetNilprogression G r) :
    Subgroup D.envelopeSubgroup :=
  D.finitePart.subgroupOf D.envelopeSubgroup

/-- Unfolding identity for `Group.CosetNilprogression.envelopeNormalPart`. -/
theorem CosetNilprogression.envelopeNormalPart_def {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeNormalPart = D.finitePart.subgroupOf D.envelopeSubgroup := rfl

/-- Membership characterization for `Group.CosetNilprogression.envelopeNormalPart`. -/
@[simp, grind =] theorem CosetNilprogression.mem_envelopeNormalPart_iff {r : ℕ}
    (D : CosetNilprogression G r) {g : D.envelopeSubgroup} :
    g ∈ D.envelopeNormalPart ↔ (g : G) ∈ D.finitePart :=
  Subgroup.mem_subgroupOf

/-- `Group.CosetNilprogression.envelopeSubgroup` lies in the normalizer of `D.finitePart`. -/
theorem CosetNilprogression.envelopeSubgroup_le_normalizer {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeSubgroup ≤ Subgroup.normalizer (D.finitePart : Set G) :=
  fun _ hg ↦ (D.mem_envelopeSubgroup_iff.mp hg).1

namespace CosetNilprogression

/-- `Group.CosetNilprogression.envelopeNormalPart` is normal in
`Group.CosetNilprogression.envelopeSubgroup`. -/
instance instNormalEnvelopeNormalPart {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeNormalPart.Normal where
  conj_mem n hn g :=
    (Subgroup.mem_normalizer_iff.mp (D.envelopeSubgroup_le_normalizer g.property) (n : G)).mp hn

end CosetNilprogression

/-- The subgroup fiber `D.finitePart` is contained in `D.envelopeSubgroup`. -/
theorem CosetNilprogression.finitePart_le_envelopeSubgroup {r : ℕ} (D : CosetNilprogression G r) :
    D.finitePart ≤ D.envelopeSubgroup := by
  intro h hh
  let h' : Subgroup.normalizer (D.finitePart : Set G) := ⟨h, Subgroup.le_normalizer hh⟩
  have h1 : D.finitePart.normalizerQuotientMk h' = 1 :=
    (D.finitePart.normalizerQuotientMk_eq_one_iff h').mpr hh
  exact D.mem_envelopeSubgroup_iff.mpr ⟨h'.property, h1 ▸ one_mem _⟩

/-- Every ambient generator `D.ambientGen i` belongs to `D.envelopeSubgroup`. -/
theorem CosetNilprogression.ambientGen_mem_envelopeSubgroup {r : ℕ} (D : CosetNilprogression G r)
    (i : Fin r) : D.ambientGen i ∈ D.envelopeSubgroup :=
  D.mem_envelopeSubgroup_iff.mpr
    ⟨(D.normalizerGen i).property, D.quotientProgression.gen_mem_subgroup i⟩

/-- The ambient carrier `D.carrier` is contained in `D.envelopeSubgroup`. -/
theorem CosetNilprogression.carrier_subset_envelopeSubgroup {r : ℕ} (D : CosetNilprogression G r) :
    D.carrier ⊆ (D.envelopeSubgroup : Set G) := by
  rw [CosetNilprogression.carrier_def]
  rintro _ ⟨h, hh, w, hw, rfl⟩
  exact D.envelopeSubgroup.mul_mem (D.finitePart_le_envelopeSubgroup hh)
    (noncommProgression_subset_subgroup D.scale D.ambientGen_mem_envelopeSubgroup hw)

private lemma CosetNilprogression.finitePart_subset_carrier {r : ℕ} {D : CosetNilprogression G r}
    (hN : ∀ i : Fin r, 0 ≤ D.scale i) : (D.finitePart : Set G) ⊆ D.carrier := by
  rw [CosetNilprogression.carrier_def]
  exact fun h hh ↦ ⟨h, hh, 1, one_mem_noncommProgression D.ambientGen hN, mul_one h⟩

private lemma CosetNilprogression.ambientGen_mem_carrier {r : ℕ} {D : CosetNilprogression G r}
    (hN : ∀ i : Fin r, 1 ≤ D.scale i) (i : Fin r) : D.ambientGen i ∈ D.carrier := by
  rw [CosetNilprogression.carrier_def]
  exact ⟨1, D.finitePart.one_mem, D.ambientGen i, gen_mem_noncommProgression hN i,
    one_mul (D.ambientGen i)⟩

private lemma CosetNilprogression.envelopeSubgroup_le_of_carrier_subset {r : ℕ}
    {D : CosetNilprogression G r} {L : Subgroup G} (hN : ∀ i : Fin r, 1 ≤ D.scale i)
    (hsub : D.carrier ⊆ (L : Set G)) : D.envelopeSubgroup ≤ L := by
  intro g hg
  obtain ⟨hgn, hgq⟩ := D.mem_envelopeSubgroup_iff.mp hg
  let x : Subgroup.normalizer (D.finitePart : Set G) := ⟨g, hgn⟩
  have hmap : D.quotientProgression.subgroup =
      (Subgroup.closure (Set.range D.normalizerGen)).map D.finitePart.normalizerQuotientMk := by
    rw [Nilprogression.subgroup_def, MonoidHom.map_closure, ← Set.range_comp]; rfl
  rw [hmap] at hgq
  rcases hgq with ⟨w, hw, hwx⟩
  have h1 : D.finitePart.normalizerQuotientMk (x * w⁻¹) = 1 := by
    rw [map_mul, map_inv, ← hwx, mul_inv_cancel]
  have hdiff : ((x * w⁻¹ : Subgroup.normalizer (D.finitePart : Set G)) : G) ∈ D.finitePart :=
    (D.finitePart.normalizerQuotientMk_eq_one_iff (x * w⁻¹)).mp h1
  have hwL : (w : G) ∈ L := by
    refine Subgroup.closure_induction (fun y hy ↦ ?_) L.one_mem
      (fun _ _ _ _ ↦ L.mul_mem) (fun _ _ ↦ L.inv_mem) hw
    rcases hy with ⟨i, rfl⟩
    exact hsub (D.ambientGen_mem_carrier hN i)
  have hxL : ((x * w⁻¹ : Subgroup.normalizer (D.finitePart : Set G)) : G) ∈ L :=
    hsub (D.finitePart_subset_carrier (fun i ↦ zero_le_one.trans (hN i)) hdiff)
  have heq : g = ((x * w⁻¹ : Subgroup.normalizer (D.finitePart : Set G)) : G) * (w : G) := by
    simp [x, mul_assoc]
  exact heq ▸ L.mul_mem hxL hwL

/-- Canonical surjective quotient homomorphism from
`Group.CosetNilprogression.envelopeSubgroup` onto `D.quotientProgression.subgroup` inside
$N_G(H) / H$. -/
def CosetNilprogression.envelopeQuotientHom {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeSubgroup →* D.quotientProgression.subgroup :=
  (D.finitePart.normalizerQuotientMk.comp
    (Subgroup.inclusion D.envelopeSubgroup_le_normalizer)).codRestrict
    D.quotientProgression.subgroup fun g ↦ (D.mem_envelopeSubgroup_iff.mp g.property).2

/-- Unfolding identity for `Group.CosetNilprogression.envelopeQuotientHom`. -/
theorem CosetNilprogression.envelopeQuotientHom_def {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeQuotientHom =
      (D.finitePart.normalizerQuotientMk.comp
        (Subgroup.inclusion D.envelopeSubgroup_le_normalizer)).codRestrict
        D.quotientProgression.subgroup (fun g ↦ (D.mem_envelopeSubgroup_iff.mp g.property).2) := rfl

/-- Evaluation of `Group.CosetNilprogression.envelopeQuotientHom` as a coset in
`D.finitePart.normalizerQuotient`. -/
@[simp, grind =] theorem CosetNilprogression.coe_envelopeQuotientHom_apply {r : ℕ}
    (D : CosetNilprogression G r) (g : D.envelopeSubgroup) :
    (D.envelopeQuotientHom g : D.finitePart.normalizerQuotient) =
      D.finitePart.normalizerQuotientMk ⟨(g : G), D.envelopeSubgroup_le_normalizer g.property⟩ :=
          rfl

/-- `Group.CosetNilprogression.envelopeQuotientHom` is surjective. -/
theorem CosetNilprogression.envelopeQuotientHom_surjective {r : ℕ} (D : CosetNilprogression G r) :
    Function.Surjective D.envelopeQuotientHom := by
  rintro ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := D.finitePart.normalizerQuotientMk_surjective q
  exact ⟨⟨(x : G), D.mem_envelopeSubgroup_iff.mpr ⟨x.property, hq⟩⟩, rfl⟩

/-- The kernel of `Group.CosetNilprogression.envelopeQuotientHom` is
`Group.CosetNilprogression.envelopeNormalPart`. -/
@[simp, grind =] theorem CosetNilprogression.ker_envelopeQuotientHom {r : ℕ}
    (D : CosetNilprogression G r) :
    D.envelopeQuotientHom.ker = D.envelopeNormalPart := by
  ext g
  rw [MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one, coe_envelopeQuotientHom_apply,
    mem_envelopeNormalPart_iff, D.finitePart.normalizerQuotientMk_eq_one_iff]

/-- Canonical isomorphism identifying `D.envelopeSubgroup ⧸ D.envelopeNormalPart` with the
generated subgroup `D.quotientProgression.subgroup` inside $N_G(H) / H$. -/
noncomputable def CosetNilprogression.envelopeQuotientEquiv {r : ℕ} (D : CosetNilprogression G r) :
    (D.envelopeSubgroup ⧸ D.envelopeNormalPart) ≃* D.quotientProgression.subgroup :=
  (QuotientGroup.quotientMulEquivOfEq D.ker_envelopeQuotientHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D.envelopeQuotientHom
      D.envelopeQuotientHom_surjective)

/-- Unfolding identity for `Group.CosetNilprogression.envelopeQuotientEquiv`. -/
theorem CosetNilprogression.envelopeQuotientEquiv_def {r : ℕ} (D : CosetNilprogression G r) :
    D.envelopeQuotientEquiv =
      (QuotientGroup.quotientMulEquivOfEq D.ker_envelopeQuotientHom.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective D.envelopeQuotientHom
          D.envelopeQuotientHom_surjective) := rfl

/-- `Group.CosetNilprogression.envelopeQuotientEquiv` acts on cosets via
`Group.CosetNilprogression.envelopeQuotientHom`. -/
@[simp, grind =] theorem CosetNilprogression.envelopeQuotientEquiv_mk {r : ℕ}
    (D : CosetNilprogression G r) (g : D.envelopeSubgroup) :
    D.envelopeQuotientEquiv (g : D.envelopeSubgroup ⧸ D.envelopeNormalPart) =
      D.envelopeQuotientHom g := rfl

/-- Left inverse of `Group.CosetNilprogression.envelopeQuotientEquiv` on images of
`Group.CosetNilprogression.envelopeQuotientHom`. -/
@[simp, grind =] theorem CosetNilprogression.envelopeQuotientEquiv_symm_apply {r : ℕ}
    (D : CosetNilprogression G r) (g : D.envelopeSubgroup) :
    D.envelopeQuotientEquiv.symm (D.envelopeQuotientHom g) =
      (g : D.envelopeSubgroup ⧸ D.envelopeNormalPart) :=
  D.envelopeQuotientEquiv.symm_apply_apply (g : D.envelopeSubgroup ⧸ D.envelopeNormalPart)

private lemma exists_subset_self_mul_subgroup_of_subset_mul {A X : Set G} (G₀ : Subgroup G)
    (hX : X.Finite) (hcov : A ⊆ X * (G₀ : Set G)) :
    ∃ Z : Set G, Z.Finite ∧ Z ⊆ A ∧ Z.ncard ≤ X.ncard ∧ A ⊆ Z * (G₀ : Set G) := by
  classical
  let FX : Finset G := hX.toFinset
  let Q : G → Prop := fun x ↦ ((x • (G₀ : Set G)) ∩ A).Nonempty
  let pick : G → G := fun x ↦ if hx : Q x then hx.choose else 1
  let FZ : Finset G := (FX.filter Q).image pick
  refine ⟨(FZ : Set G), FZ.finite_toSet, ?_, ?_, ?_⟩
  · rintro _ hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨x, hx', rfl⟩
    have hxQ : Q x := (Finset.mem_filter.mp hx').2
    simp only [pick, hxQ, ↓reduceDIte]
    exact hxQ.choose_spec.2
  · rw [Set.ncard_coe_finset, ← hX.coe_toFinset, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (Finset.card_filter_le _ _)
  · intro a ha
    rcases Set.mem_mul.mp (hcov ha) with ⟨x, hxX, g, hg, rfl⟩
    have hxFX : x ∈ FX := hX.mem_toFinset.mpr hxX
    have hxQ : Q x := ⟨x * g, ⟨g, hg, rfl⟩, ha⟩
    have hspec : pick x ∈ (x • (G₀ : Set G)) ∩ A := by
      simp only [pick, hxQ, ↓reduceDIte]; exact hxQ.choose_spec
    rcases Set.mem_smul_set.mp hspec.1 with ⟨g₀, hg₀, hxg₀⟩
    rw [smul_eq_mul] at hxg₀
    refine ⟨pick x, Finset.mem_coe.mpr (Finset.mem_image_of_mem pick
      (Finset.mem_filter.mpr ⟨hxFX, hxQ⟩)), g₀⁻¹ * g, G₀.mul_mem (G₀.inv_mem hg₀) hg, ?_⟩
    rw [← hxg₀]; group

private lemma CosetNilprogression.closure_quotientGen_eq_top {r : ℕ}
    (D : CosetNilprogression G r) :
    Subgroup.closure
      ((fun i : Fin r ↦ QuotientGroup.mk' D.envelopeNormalPart
        ⟨D.ambientGen i, D.ambientGen_mem_envelopeSubgroup i⟩) '' Set.univ) = ⊤ := by
  let S₀ := (fun i : Fin r ↦ QuotientGroup.mk' D.envelopeNormalPart
    ⟨D.ambientGen i, D.ambientGen_mem_envelopeSubgroup i⟩) '' Set.univ
  let φ := D.quotientProgression.subgroup.subtype.comp D.envelopeQuotientEquiv.toMonoidHom
  have hinj : Function.Injective φ :=
    Subtype.val_injective.comp D.envelopeQuotientEquiv.injective
  have himg : φ '' S₀ = Set.range D.quotientProgression.gen := by
    ext z
    simp only [S₀, φ, Set.mem_image, Set.mem_univ, true_and, Set.mem_range,
      exists_exists_eq_and, MonoidHom.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom, QuotientGroup.mk'_apply, envelopeQuotientEquiv_mk,
      coe_envelopeQuotientHom_apply, ambientGen_apply, quotientProgression_gen]
  apply top_unique
  intro q _
  have hmem : φ q ∈ (Subgroup.closure S₀).map φ := by
    rw [MonoidHom.map_closure, himg, ← Nilprogression.subgroup_def]
    exact (D.envelopeQuotientEquiv q).property
  rcases hmem with ⟨q', hq', hqq'⟩
  exact hinj hqq' ▸ hq'

/-- Unconditional algebraic envelope construction: every coset nilprogression $P \subseteq A^4$ of
rank $r$ and step $s$ in $C_{\mathrm{nf}}$-normal form covering $A \subseteq X \cdot P$ with
$|X| \le M$ induces a virtually nilpotent envelope $(G_0, H)$ satisfying
`Group.IsVirtuallyNilpotentEnvelope A G₀ H r s M`. -/
theorem exists_isVirtuallyNilpotentEnvelope_of_isCosetNilprogressionInNormalForm {A X P : Set G}
    {r s : ℕ} {Cnf M : ℝ} (hX : X.Finite) (hXM : (X.ncard : ℝ) ≤ M)
    (hP : IsCosetNilprogressionInNormalForm P r s Cnf) (hPA4 : P ⊆ A ^ 4) (hcov : A ⊆ X * P) :
    ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
      IsVirtuallyNilpotentEnvelope A G₀ H r s M := by
  rw [isCosetNilprogressionInNormalForm_iff] at hP
  rcases hP with ⟨D, hD, rfl⟩
  rw [CosetNilprogression.isInNormalForm_iff, Nilprogression.isInNormalForm_iff,
    Nilprogression.isStepNilprogression_iff] at hD
  have hN : ∀ i : Fin r, 1 ≤ D.scale i := by
    simpa only [CosetNilprogression.quotientProgression_scale] using hD.2.2.1.1
  have hnil : IsNilpotentOfStep D.quotientProgression.subgroup s := hD.2.2.1.2
  let G₀ := D.envelopeSubgroup
  let H := D.envelopeNormalPart
  let genG₀ : Fin r → G₀ := fun i ↦ ⟨D.ambientGen i, D.ambientGen_mem_envelopeSubgroup i⟩
  let S₀ : Set (G₀ ⧸ H) := (fun i : Fin r ↦ QuotientGroup.mk' H (genG₀ i)) '' Set.univ
  obtain ⟨Z, hZfin, hZA, hZX, hZcov⟩ := exists_subset_self_mul_subgroup_of_subset_mul G₀ hX
    (hcov.trans (Set.mul_subset_mul_left D.carrier_subset_envelopeSubgroup))
  refine ⟨G₀, H, inferInstance,
    D.envelopeSubgroup_le_of_carrier_subset hN
      (hPA4.trans (Subgroup.pow_subset Subgroup.subset_closure)),
    Set.Finite.of_finite_image (hD.1.subset fun _ ⟨h, hh, hval⟩ ↦ hval ▸ hh)
      Subtype.val_injective.injOn,
    fun _ ⟨h, hh, hval⟩ ↦ hval ▸ hPA4 (D.finitePart_subset_carrier
      (fun i ↦ zero_le_one.trans (hN i)) hh),
    ⟨S₀, Set.toFinite S₀, (Set.ncard_image_le Set.finite_univ).trans (by simp),
      fun _ ⟨i, _, hq⟩ ↦ hq ▸ ⟨genG₀ i, hPA4 (D.ambientGen_mem_carrier hN i), rfl⟩,
      D.closure_quotientGen_eq_top⟩,
    (isNilpotentOfStep_congr D.envelopeQuotientEquiv).mpr hnil,
    ⟨Z, hZfin, hZA, (Nat.cast_le.mpr hZX).trans hXM, hZcov⟩⟩

end EnvelopeConstruction

/-- Quantitative deduction of bounded-rank, bounded-step virtually nilpotent envelopes (preserving
the step bound $s \le 6 \lfloor \log_2 K \rfloor + 6$) from
`Group.BreuillardGreenTaoCosetNilprogression`. -/
theorem exists_isVirtuallyNilpotentEnvelope_of_breuillardGreenTaoCosetNilprogression.{u}
    (hBGT : BreuillardGreenTaoCosetNilprogression.{u}) {K : ℝ} (hK : 1 ≤ K) :
    ∃ (M : ℝ) (s r : ℕ), 1 ≤ M ∧ (s : ℤ) ≤ 6 * ⌊Real.logb 2 K⌋ + 6 ∧
      ∀ (G : Type u) [Group G] (A : Set G), A.Finite → IsApproximateSubgroup K A →
        ∃ (G₀ : Subgroup G) (H : Subgroup G₀) (_ : H.Normal),
          IsVirtuallyNilpotentEnvelope A G₀ H r s M := by
  obtain ⟨Ccov, Cnf, R, S, hCcov, _, hSlog, hcoset⟩ :=
    breuillardGreenTaoCosetNilprogression_iff.mp hBGT hK
  refine ⟨Ccov, S, R, hCcov, hSlog, fun G _ A hAfin hA ↦ ?_⟩
  obtain ⟨X, P, r, s, hXfin, _, hrR, hsS, hP, hPA4, hXcard, hcov⟩ := hcoset G A hAfin hA
  obtain ⟨G₀, H, hHnorm, henv⟩ :=
    exists_isVirtuallyNilpotentEnvelope_of_isCosetNilprogressionInNormalForm hXfin hXcard hP hPA4
      hcov
  exact ⟨G₀, H, hHnorm, henv.mono hrR hsS le_rfl⟩

/-- Under standard Lean axioms, implication `(i) ⇒ (ii)` of the Breuillard–Green–Tao structure
theorem:
`Group.BreuillardGreenTaoCosetNilprogression` implies
`Group.BreuillardGreenTaoVirtualNilpotentEnvelope` with the exact same step bound
$s \le 6 \lfloor \log_2 K \rfloor + 6$. -/
theorem breuillardGreenTaoVirtualNilpotentEnvelope_of_cosetNilprogression.{u}
    (hBGT : BreuillardGreenTaoCosetNilprogression.{u}) :
    BreuillardGreenTaoVirtualNilpotentEnvelope.{u} :=
  breuillardGreenTaoVirtualNilpotentEnvelope_iff.mpr fun {_} hK ↦
    exists_isVirtuallyNilpotentEnvelope_of_breuillardGreenTaoCosetNilprogression hBGT hK

/-- Infinite `[Nontrivial]` positive witness: the rank-$1$ coset nilprogression carrier on
`Multiplicative ℤ` admits a step-$1$, rank-$1$ virtually nilpotent envelope. -/
theorem exists_isVirtuallyNilpotentEnvelope_intCosetNilprogressionWitness :
    ∃ (G₀ : Subgroup (Multiplicative ℤ)) (H : Subgroup G₀) (_ : H.Normal),
      IsVirtuallyNilpotentEnvelope intCosetNilprogressionWitness.carrier G₀ H 1 1 1 := by
  have hP := isCosetNilprogressionInNormalForm_intWitness
  exact exists_isVirtuallyNilpotentEnvelope_of_isCosetNilprogressionInNormalForm
    (X := ({1} : Set (Multiplicative ℤ))) (Set.finite_singleton 1) (by simp) hP
    (Set.subset_pow hP.one_mem (by decide)) (by simp)

/-- Non-tautology witness on a `[Nontrivial]` non-nilpotent group: on
$\mathrm{Perm}(\mathrm{Fin}\ 3)$, $G_0 = \top$ and $H = \bot$ never form a virtually nilpotent
envelope of $\{1\}$. -/
theorem not_isVirtuallyNilpotentEnvelope_perm_fin_three (r s : ℕ) (M : ℝ) :
    ¬ IsVirtuallyNilpotentEnvelope ({1} : Set (Equiv.Perm (Fin 3))) ⊤ ⊥ r s M :=
  fun h ↦ bot_ne_top (top_unique (h.1.trans Subgroup.closure_singleton_one.le))

end VirtuallyNilpotentEnvelopeTheorem
end Group

end
