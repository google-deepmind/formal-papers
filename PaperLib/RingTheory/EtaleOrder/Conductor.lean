module

public import Mathlib.RingTheory.Conductor
public import TauCeti.RingTheory.Conductor
public import TauCeti.RingTheory.Ideal.Conductor

/-!
# Conductor Ideals, Ideal Gluing, Prime Localizations, and Unit Group Quotients

For a commutative $Z$-algebra $\mathcal{O}$ and a $Z$-subalgebra $S \subseteq \mathcal{O}$, this
module develops the ideal-theoretic, local, and unit-group structure of the conductor ideal
$\mathfrak{f}(S, \mathcal{O}) = \{a \in \mathcal{O} \mid \forall b \in \mathcal{O},\; a b \in S\}$:

1. **Conductor submodules, conductor ideals, and ideal gluing**: over commutative semirings, the
   relative conductor submodule `Subalgebra.conductorSubmodule`, the conductor ideal
   `Subalgebra.conductorIdeal` as the largest ideal of $\mathcal{O}$ contained in $S$, lattice
   monotonicity and finite-meet preservation, and the ideal-gluing subalgebra `Subalgebra.addIdeal`.
2. **Monogenic, base-conductor, modular contraction, and coprime bridges**: over commutative rings,
   bridges to `_root_.conductor` (`Subalgebra.conductorIdeal_adjoin_singleton`) and
   `TauCeti.Algebra.conductor` (`Subalgebra.comap_conductorIdeal`), modular contraction of ideal
   joins (`Subalgebra.comap_sup_eq_of_le_conductorIdeal`), coprime ideal and quotient-ring bridges
   (`Subalgebra.quotientComapEquivOfCoprimeConductorIdeal`), and nontrivial witnesses on
   $\mathbb{Z} \subseteq \mathbb{Z} \times \mathbb{Z}$.
3. **Prime localization away from the conductor**: for a prime ideal $\mathfrak{P} \subset
   \mathcal{O}$ with $\mathfrak{f}(S, \mathcal{O}) \not\le \mathfrak{P}$ lying over
   $\mathfrak{p} \subset S$, the canonical local ring homomorphism
   $S_{\mathfrak{p}} \to \mathcal{O}_{\mathfrak{P}}$ is bijective
   (`Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe`).
4. **Unit group quotients modulo conductor ideals**: for $I \le \mathfrak{f}(S, \mathcal{O})$, a
   unit $u \in \mathcal{O}^\times$ comes from $S^\times$ iff its reduction in
   $(\mathcal{O} \mathbin{/} I)^\times$ comes from $(S \mathbin{/} (I \cap S))^\times$, yielding an
   injective homomorphism `Subalgebra.unitQuotientInjectiveHom` and, under surjective unit
   reduction, a multiplicative equivalence `Subalgebra.unitQuotientMulEquiv`.

## Main declarations

- `Subalgebra.conductorSubmodule`, `Subalgebra.conductorIdeal`, `Subalgebra.addIdeal`: relative
  conductor submodules, ambient conductor ideals, and ideal-gluing subalgebras.
- `Subalgebra.conductorIdeal_adjoin_singleton`, `Subalgebra.comap_conductorIdeal`: bridges to
  `_root_.conductor` and `TauCeti.Algebra.conductor`.
- `Subalgebra.comap_sup_eq_of_le_conductorIdeal`,
  `Subalgebra.comap_map_of_coprime_comap_conductorIdeal`,
  `Subalgebra.map_comap_of_coprime_conductorIdeal`,
  `Subalgebra.quotientComapEquivOfCoprimeConductorIdeal`: modular contraction and coprime bridges.
- `Subalgebra.localRingHom_bijective_of_not_conductorIdeal_le`,
  `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe`: prime localization away from the
  conductor.
- `Subalgebra.quotientComapToQuotientRingHom`,
  `Subalgebra.mem_range_unitsMap_iff_of_le_conductorIdeal`, `Subalgebra.unitQuotientHom`,
  `Subalgebra.ker_unitQuotientHom_of_le_conductorIdeal`, `Subalgebra.unitQuotientInjectiveHom`,
  `Subalgebra.unitQuotientMulEquiv`: unit group quotient exactness and isomorphism.

## Source correspondence

- `sec:conductor_localization_and_unit_quotient`: module overview of conductor ideals, ideal
  gluing, prime localizations away from the conductor, and unit group quotients.
- `def:conductor_ideal_and_gluing`: `Subalgebra.conductorSubmodule`,
  `Subalgebra.conductorSubmodule_def`, `Subalgebra.mem_conductorSubmodule_iff`,
  `Subalgebra.conductorIdeal`, `Subalgebra.conductorIdeal_def`, `Subalgebra.mem_conductorIdeal_iff`,
  `Subalgebra.conductorSubmodule_top_eq_restrictScalars_conductorIdeal`, `Subalgebra.addIdeal`,
  `Subalgebra.addIdeal_def`, `Subalgebra.mem_addIdeal_iff`, `Subalgebra.toSubmodule_addIdeal`.
- `prop:conductor_ideal_and_gluing_properties`: `Subalgebra.conductorIdeal_subset`,
  `Subalgebra.le_conductorIdeal_iff`, `Subalgebra.conductorIdeal_eq_top_iff`,
  `Subalgebra.conductorIdeal_top`, `Subalgebra.conductorIdeal_mono`,
  `Subalgebra.conductorIdeal_inf`, `Subalgebra.le_addIdeal`,
  `Subalgebra.le_conductorIdeal_addIdeal`, `Subalgebra.addIdeal_eq_of_le_of_subset`,
  `Subalgebra.conductorIdeal_adjoin_singleton`, `Subalgebra.comap_conductorIdeal`,
  `Subalgebra.comap_sup_eq_of_le_conductorIdeal`, `Subalgebra.comap_conductorIdeal_sup_eq`,
  `Subalgebra.comap_map_of_coprime_comap_conductorIdeal`,
  `Subalgebra.map_comap_of_coprime_conductorIdeal`,
  `Subalgebra.quotientComapEquivOfCoprimeConductorIdeal`,
  `Subalgebra.quotientComapEquivOfCoprimeConductorIdeal_def`,
  `Subalgebra.quotientComapEquivOfCoprimeConductorIdeal_apply_mk`,
  `Subalgebra.conductorIdeal_bot_int_prod`, `Subalgebra.conductorIdeal_bot_int_prod_ne_top`.
- `thm:conductor_localization_at_prime`:
  `Subalgebra.localRingHom_bijective_of_not_conductorIdeal_le`,
  `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe`,
  `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe_def`,
  `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe_apply`,
  `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe_symm_localRingHom`,
  `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe_symm_algebraMap`.
- `thm:unit_group_quotient_exact_sequence`: `Subalgebra.quotientComapToQuotientRingHom`,
  `Subalgebra.quotientComapToQuotientRingHom_def`, `Subalgebra.quotientComapToQuotientRingHom_mk`,
  `Subalgebra.quotientComapToQuotientRingHom_injective`,
  `Subalgebra.unitsMap_quotientComapToQuotientRingHom_injective`,
  `Subalgebra.unitsMap_quotientMk_mem_range_of_mem_range`,
  `Subalgebra.mem_range_unitsMap_iff_of_le_conductorIdeal`, `Subalgebra.unitQuotientHom`,
  `Subalgebra.unitQuotientHom_def`, `Subalgebra.unitQuotientHom_apply`,
  `Subalgebra.ker_unitQuotientHom_of_le_conductorIdeal`, `Subalgebra.unitQuotientInjectiveHom`,
  `Subalgebra.unitQuotientInjectiveHom_def`, `Subalgebra.unitQuotientInjectiveHom_mk`,
  `Subalgebra.unitQuotientInjectiveHom_injective`, `Subalgebra.unitQuotientMulEquiv`,
  `Subalgebra.unitQuotientMulEquiv_def`, `Subalgebra.unitQuotientMulEquiv_apply`,
  `Subalgebra.unitQuotientMulEquiv_symm_mk`.

## References

* Malors Espinosa, *Zeta Functions of Certain Quadratic Orders*, arXiv:2402.08007 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Subalgebra

section ConductorSubmodule

variable {Z A : Type*} [CommSemiring Z] [CommSemiring A] [Algebra Z A]

/-- For $Z$-subalgebras $S, \mathcal{O}_A \subseteq A$ of a commutative $Z$-algebra $A$ over a
commutative semiring $Z$, the ambient conductor $Z$-submodule of $S$ relative to $\mathcal{O}_A$ is
the submodule colon quotient $S \mathbin{/} \mathcal{O}_A$. -/
def conductorSubmodule (S O_A : Subalgebra Z A) : Submodule Z A :=
  S.toSubmodule / O_A.toSubmodule

/-- Definitional unfolding of `Subalgebra.conductorSubmodule` as a submodule quotient. -/
lemma conductorSubmodule_def (S O_A : Subalgebra Z A) :
    S.conductorSubmodule O_A = S.toSubmodule / O_A.toSubmodule := rfl

/-- Membership characterization for `Subalgebra.conductorSubmodule`. -/
@[simp, grind =] lemma mem_conductorSubmodule_iff {S O_A : Subalgebra Z A} {x : A} :
    x ∈ S.conductorSubmodule O_A ↔ ∀ y ∈ O_A, x * y ∈ S := Iff.rfl

end ConductorSubmodule

section ConductorIdealAndGluing

variable {Z O : Type*} [CommSemiring Z] [CommSemiring O] [Algebra Z O]

/-- The conductor ideal $\mathfrak{f}(S, \mathcal{O}) = \{a \in \mathcal{O} \mid \forall b \in
\mathcal{O},\; a b \in S\}$ of a $Z$-subalgebra $S \subseteq \mathcal{O}$ inside a commutative
$Z$-algebra $\mathcal{O}$ over a commutative semiring $Z$. -/
def conductorIdeal (S : Subalgebra Z O) : Ideal O where
  carrier := {a : O | ∀ b : O, a * b ∈ S}
  zero_mem' b := by simp only [zero_mul, zero_mem]
  add_mem' ha hb c := by simpa only [add_mul] using S.add_mem (ha c) (hb c)
  smul_mem' c a ha b := by simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using ha (c * b)

/-- Underlying carrier characterization of `Subalgebra.conductorIdeal`. -/
lemma conductorIdeal_def (S : Subalgebra Z O) :
    (S.conductorIdeal : Set O) = {a : O | ∀ b : O, a * b ∈ S} := rfl

/-- Membership characterization for `Subalgebra.conductorIdeal`. -/
@[simp, grind =] lemma mem_conductorIdeal_iff {S : Subalgebra Z O} {a : O} :
    a ∈ S.conductorIdeal ↔ ∀ b : O, a * b ∈ S := Iff.rfl

/-- Relative to the top subalgebra $\top \subseteq \mathcal{O}$, `Subalgebra.conductorSubmodule`
coincides with the $Z$-scalar restriction of `Subalgebra.conductorIdeal`. -/
@[simp, grind =] lemma conductorSubmodule_top_eq_restrictScalars_conductorIdeal
    (S : Subalgebra Z O) :
    S.conductorSubmodule ⊤ = S.conductorIdeal.restrictScalars Z := by
  ext x
  simp only [mem_conductorSubmodule_iff, Algebra.mem_top, forall_const,
    Submodule.restrictScalars_mem, mem_conductorIdeal_iff]

/-- Every element of the conductor ideal $\mathfrak{f}(S, \mathcal{O})$ belongs to $S$. -/
lemma conductorIdeal_subset (S : Subalgebra Z O) : (S.conductorIdeal : Set O) ⊆ S :=
  fun _ ha ↦ SetLike.mem_coe.mpr (by simpa only [mul_one] using ha 1)

/-- The conductor ideal $\mathfrak{f}(S, \mathcal{O})$ is the largest ideal of $\mathcal{O}$ whose
underlying set is contained in $S$. -/
lemma le_conductorIdeal_iff (S : Subalgebra Z O) (I : Ideal O) :
    I ≤ S.conductorIdeal ↔ (I : Set O) ⊆ S :=
  ⟨fun hI ↦ Set.Subset.trans hI S.conductorIdeal_subset,
    fun hI _ ha b ↦ hI (I.mul_mem_right b ha)⟩

/-- The conductor ideal $\mathfrak{f}(S, \mathcal{O})$ equals $\top$ if and only if $S = \top$. -/
@[simp, grind =] lemma conductorIdeal_eq_top_iff (S : Subalgebra Z O) :
    S.conductorIdeal = ⊤ ↔ S = ⊤ := by
  rw [Ideal.eq_top_iff_one, mem_conductorIdeal_iff, eq_top_iff]
  exact ⟨fun h x _ ↦ by simpa only [one_mul] using h x, fun h _ ↦ h Algebra.mem_top⟩

/-- The conductor ideal of the top $Z$-subalgebra $\top \subseteq \mathcal{O}$ is $\top$. -/
lemma conductorIdeal_top : (⊤ : Subalgebra Z O).conductorIdeal = ⊤ :=
  (conductorIdeal_eq_top_iff ⊤).mpr rfl

/-- Monotonicity of the conductor ideal for $Z$-subalgebras $S_1 \le S_2$ of $\mathcal{O}$. -/
lemma conductorIdeal_mono {S₁ S₂ : Subalgebra Z O} (h : S₁ ≤ S₂) :
    S₁.conductorIdeal ≤ S₂.conductorIdeal :=
  fun _ ha b ↦ h (ha b)

/-- The conductor ideal preserves binary intersections of $Z$-subalgebras of $\mathcal{O}$. -/
@[simp, grind =] lemma conductorIdeal_inf (S₁ S₂ : Subalgebra Z O) :
    (S₁ ⊓ S₂).conductorIdeal = S₁.conductorIdeal ⊓ S₂.conductorIdeal := by
  ext a
  simp only [mem_conductorIdeal_iff, Algebra.mem_inf, Ideal.mem_inf, forall_and]

/-- Given a $Z$-subalgebra $S \subseteq \mathcal{O}$ and an ideal $I$ of $\mathcal{O}$ over a
commutative semiring $Z$, the additive sum $S + I = \{s + x \mid s \in S,\; x \in I\}$ is a
$Z$-subalgebra of $\mathcal{O}$. -/
def addIdeal (S : Subalgebra Z O) (I : Ideal O) : Subalgebra Z O where
  carrier := {y : O | ∃ s ∈ S, ∃ x ∈ I, s + x = y}
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨s₁, hs₁, x₁, hx₁, rfl⟩
    rcases hb with ⟨s₂, hs₂, x₂, hx₂, rfl⟩
    refine ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, s₁ * x₂ + x₁ * s₂ + x₁ * x₂,
      I.add_mem (I.add_mem (I.mul_mem_left s₁ hx₂) (I.mul_mem_right s₂ hx₁))
        (I.mul_mem_left x₁ hx₂), ?_⟩
    ring
  one_mem' := ⟨1, S.one_mem, 0, I.zero_mem, add_zero 1⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨s₁, hs₁, x₁, hx₁, rfl⟩
    rcases hb with ⟨s₂, hs₂, x₂, hx₂, rfl⟩
    refine ⟨s₁ + s₂, S.add_mem hs₁ hs₂, x₁ + x₂, I.add_mem hx₁ hx₂, ?_⟩
    ring
  zero_mem' := ⟨0, S.zero_mem, 0, I.zero_mem, add_zero 0⟩
  algebraMap_mem' r := ⟨algebraMap Z O r, S.algebraMap_mem r, 0, I.zero_mem, add_zero _⟩

/-- Underlying carrier characterization of `Subalgebra.addIdeal`. -/
lemma addIdeal_def (S : Subalgebra Z O) (I : Ideal O) :
    (S.addIdeal I : Set O) = {y : O | ∃ s ∈ S, ∃ x ∈ I, s + x = y} := rfl

/-- Membership characterization for the ideal-gluing subalgebra `Subalgebra.addIdeal`. -/
@[simp, grind =] lemma mem_addIdeal_iff {S : Subalgebra Z O} {I : Ideal O} {y : O} :
    y ∈ S.addIdeal I ↔ ∃ s ∈ S, ∃ x ∈ I, s + x = y := Iff.rfl

/-- The underlying $Z$-submodule of $S + I$ equals the submodule join $S \sqcup I$. -/
@[simp, grind =] lemma toSubmodule_addIdeal (S : Subalgebra Z O) (I : Ideal O) :
    (S.addIdeal I).toSubmodule = S.toSubmodule ⊔ I.restrictScalars Z := by
  ext y
  simp only [mem_toSubmodule, mem_addIdeal_iff, Submodule.mem_sup, Submodule.restrictScalars_mem]

/-- The subalgebra $S$ is contained in the ideal-gluing subalgebra $S + I$. -/
lemma le_addIdeal (S : Subalgebra Z O) (I : Ideal O) : S ≤ S.addIdeal I :=
  fun s hs ↦ ⟨s, hs, 0, I.zero_mem, add_zero s⟩

/-- The ideal $I$ is contained in the conductor ideal $\mathfrak{f}(S + I, \mathcal{O})$. -/
lemma le_conductorIdeal_addIdeal (S : Subalgebra Z O) (I : Ideal O) :
    I ≤ (S.addIdeal I).conductorIdeal :=
  (le_conductorIdeal_iff _ _).mpr fun x hx ↦ ⟨0, S.zero_mem, x, hx, zero_add x⟩

/-- Stabilization of ideal-gluing subalgebras: if $J \le I$ are ideals of $\mathcal{O}$ and
$(I : \mathrm{Set}\;\mathcal{O}) \subseteq S + J$, then $S + I = S + J$. -/
lemma addIdeal_eq_of_le_of_subset (S : Subalgebra Z O) {I J : Ideal O}
    (hJI : J ≤ I) (hsub : (I : Set O) ⊆ S.addIdeal J) :
    S.addIdeal I = S.addIdeal J := by
  apply le_antisymm
  · rintro y ⟨s, hs, x, hx, rfl⟩
    rcases hsub hx with ⟨s', hs', j, hj, rfl⟩
    exact ⟨s + s', S.add_mem hs hs', j, hj, add_assoc s s' j⟩
  · rintro y ⟨s, hs, j, hj, rfl⟩
    exact ⟨s, hs, j, hJI hj, rfl⟩

end ConductorIdealAndGluing

section ConductorBridges

variable {Z O : Type*} [CommRing Z] [CommRing O] [Algebra Z O]

/-- For a monogenic $Z$-subalgebra $Z[x] \subseteq \mathcal{O}$ over a commutative ring $Z$,
`Subalgebra.conductorIdeal` agrees with Mathlib's `_root_.conductor` for $(Z, x)$. -/
@[simp, grind =] theorem conductorIdeal_adjoin_singleton (x : O) :
    (Algebra.adjoin Z ({x} : Set O)).conductorIdeal = _root_.conductor Z x := rfl

/-- Contracting $\mathfrak{f}(S, \mathcal{O})$ along $S \hookrightarrow \mathcal{O}$ yields the
base conductor ideal `TauCeti.Algebra.conductor S O` of $\mathcal{O}$ over $S$. -/
@[simp, grind =] theorem comap_conductorIdeal (S : Subalgebra Z O) :
    S.conductorIdeal.comap (algebraMap S O) = TauCeti.Algebra.conductor S O := by
  ext s
  simp only [Ideal.mem_comap, mem_conductorIdeal_iff, TauCeti.Algebra.mem_conductor_iff,
    Subalgebra.algebraMap_apply]
  exact ⟨fun h b ↦ ⟨⟨(s : O) * b, h b⟩, rfl⟩, fun h b ↦ let ⟨c, hc⟩ := h b; hc ▸ c.property⟩

/-- For a $Z$-subalgebra $S \subseteq \mathcal{O}$ over a commutative ring $Z$ and ideals $F, J$ of
$\mathcal{O}$ with $F \le \mathfrak{f}(S, \mathcal{O})$, contraction along $S \hookrightarrow
\mathcal{O}$ distributes over $(F \sqcup J) \cap S = (F \cap S) \sqcup (J \cap S)$. -/
lemma comap_sup_eq_of_le_conductorIdeal (S : Subalgebra Z O) {F : Ideal O}
    (hF : F ≤ S.conductorIdeal) (J : Ideal O) :
    (F ⊔ J).comap (algebraMap S O) =
      F.comap (algebraMap S O) ⊔ J.comap (algebraMap S O) := by
  apply le_antisymm
  · intro s hs
    rw [Ideal.mem_comap, Submodule.mem_sup] at hs
    rcases hs with ⟨f, hf, j, hj, hfj⟩
    let sf : S := ⟨f, S.conductorIdeal_subset (hF hf)⟩
    have hsf : sf ∈ F.comap (algebraMap S O) := hf
    have heq : (algebraMap S O) s - (algebraMap S O) sf = j := sub_eq_of_eq_add' hfj.symm
    have hsj : s - sf ∈ J.comap (algebraMap S O) := by rw [Ideal.mem_comap, map_sub, heq]; exact hj
    exact Submodule.mem_sup.mpr ⟨sf, hsf, s - sf, hsj, add_sub_cancel sf s⟩
  · exact sup_le (Ideal.comap_mono le_sup_left) (Ideal.comap_mono le_sup_right)

/-- Contraction along $S \hookrightarrow \mathcal{O}$ distributes over ideal sum with the conductor
ideal: $(\mathfrak{f}(S, \mathcal{O}) \sqcup J) \cap S = (\mathfrak{f}(S, \mathcal{O}) \cap S)
\sqcup (J \cap S)$. -/
lemma comap_conductorIdeal_sup_eq (S : Subalgebra Z O) (J : Ideal O) :
    (S.conductorIdeal ⊔ J).comap (algebraMap S O) =
      S.conductorIdeal.comap (algebraMap S O) ⊔ J.comap (algebraMap S O) :=
  S.comap_sup_eq_of_le_conductorIdeal le_rfl J

/-- Contracting an extended ideal of $S$ along $S \hookrightarrow \mathcal{O}$ recovers it whenever
it is coprime to the contracted conductor ideal $\mathfrak{f}(S, \mathcal{O}) \cap S$. -/
theorem comap_map_of_coprime_comap_conductorIdeal (S : Subalgebra Z O) {I : Ideal S}
    (hI : I ⊔ S.conductorIdeal.comap (algebraMap S O) = ⊤) :
    (I.map (algebraMap S O)).comap (algebraMap S O) = I :=
  TauCeti.comap_map_of_coprime_comap (S := S.toSubring) S.conductorIdeal_subset hI

/-- Extending a contracted ideal of $\mathcal{O}$ along $S \hookrightarrow \mathcal{O}$ recovers it
whenever it is coprime to the conductor ideal $\mathfrak{f}(S, \mathcal{O})$. -/
theorem map_comap_of_coprime_conductorIdeal (S : Subalgebra Z O) {J : Ideal O}
    (hJ : J ⊔ S.conductorIdeal = ⊤) :
    (J.comap (algebraMap S O)).map (algebraMap S O) = J :=
  TauCeti.map_comap_of_coprime (S := S.toSubring) S.conductorIdeal_subset hJ

/-- For an ideal $J \subseteq \mathcal{O}$ coprime to $\mathfrak{f}(S, \mathcal{O})$, the inclusion
$S \hookrightarrow \mathcal{O}$ induces a canonical ring isomorphism
$S \mathbin{/} (J \cap S) \simeq+* \mathcal{O} \mathbin{/} J$. -/
noncomputable def quotientComapEquivOfCoprimeConductorIdeal (S : Subalgebra Z O) {J : Ideal O}
    (hJ : J ⊔ S.conductorIdeal = ⊤) :
    (S ⧸ J.comap (algebraMap S O)) ≃+* (O ⧸ J) :=
  TauCeti.quotientComapEquivOfCoprime (S := S.toSubring) S.conductorIdeal_subset hJ

/-- Definitional characterization of `Subalgebra.quotientComapEquivOfCoprimeConductorIdeal`. -/
lemma quotientComapEquivOfCoprimeConductorIdeal_def (S : Subalgebra Z O) {J : Ideal O}
    (hJ : J ⊔ S.conductorIdeal = ⊤) :
    S.quotientComapEquivOfCoprimeConductorIdeal hJ =
      TauCeti.quotientComapEquivOfCoprime (S := S.toSubring) S.conductorIdeal_subset hJ := rfl

/-- `Subalgebra.quotientComapEquivOfCoprimeConductorIdeal` maps the residue class of $s \in S$ to
the residue class of $s$ in $\mathcal{O} \mathbin{/} J$. -/
@[simp, grind =] theorem quotientComapEquivOfCoprimeConductorIdeal_apply_mk
    (S : Subalgebra Z O) {J : Ideal O} (hJ : J ⊔ S.conductorIdeal = ⊤) (s : S) :
    S.quotientComapEquivOfCoprimeConductorIdeal hJ
        (Ideal.Quotient.mk (J.comap (algebraMap S O)) s) =
      Ideal.Quotient.mk J (s : O) :=
  TauCeti.quotientComapEquivOfCoprime_apply_mk (S := S.toSubring) S.conductorIdeal_subset hJ s

end ConductorBridges

section ConductorWitnesses

/-- For the diagonal $\mathbb{Z}$-subalgebra $\bot \subseteq \mathbb{Z} \times \mathbb{Z}$, the
conductor ideal is the zero ideal $\bot$. -/
theorem conductorIdeal_bot_int_prod : (⊥ : Subalgebra ℤ (ℤ × ℤ)).conductorIdeal = ⊥ := by
  ext ⟨a, b⟩
  simp only [mem_conductorIdeal_iff, Ideal.mem_bot, Prod.mk_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨m, hm⟩ := Algebra.mem_bot.mp (h (1, 0))
    obtain ⟨n, hn⟩ := Algebra.mem_bot.mp (h (0, 1))
    simp only [Prod.mk_mul_mk, mul_one, mul_zero] at hm hn
    exact ⟨(Prod.mk.inj hm).1.symm.trans (Prod.mk.inj hm).2,
      (Prod.mk.inj hn).2.symm.trans (Prod.mk.inj hn).1⟩
  · rintro ⟨rfl, rfl⟩ y
    change (0 : ℤ × ℤ) * y ∈ (⊥ : Subalgebra ℤ (ℤ × ℤ))
    rw [zero_mul]
    exact zero_mem _

/-- For the diagonal $\mathbb{Z}$-subalgebra $\bot \subseteq \mathbb{Z} \times \mathbb{Z}$, the
conductor ideal is strictly smaller than $\top$. -/
theorem conductorIdeal_bot_int_prod_ne_top : (⊥ : Subalgebra ℤ (ℤ × ℤ)).conductorIdeal ≠ ⊤ := by
  rw [conductorIdeal_bot_int_prod]
  exact bot_ne_top

end ConductorWitnesses

section ConductorLocalization

variable {Z O : Type*} [CommRing Z] [CommRing O] [Algebra Z O]

/-- If a prime ideal $\mathfrak{P}$ of a commutative $Z$-algebra $\mathcal{O}$ over a commutative
ring $Z$ does not contain $\mathfrak{f}(S, \mathcal{O})$ and lies over a prime ideal $\mathfrak{p}$
of $S$, then $S_{\mathfrak{p}} \to \mathcal{O}_{\mathfrak{P}}$ is bijective. -/
theorem localRingHom_bijective_of_not_conductorIdeal_le
    {S : Subalgebra Z O} {P : Ideal O} [P.IsPrime] (hP : ¬ S.conductorIdeal ≤ P)
    (p : Ideal S) [p.IsPrime] [P.LiesOver p] :
    Function.Bijective (Localization.localRingHom p P (algebraMap S O) (P.over_def p)) := by
  obtain ⟨a, ha, haP⟩ := not_le_iff_exists_mem_notMem.mp hP
  exact Localization.localRingHom_bijective_of_saturated_inf_eq_top O
    (top_le_iff.mp fun y _ ↦ ⟨a, ⟨haP, S.conductorIdeal_subset ha⟩, ha y⟩) p

/-- Canonical ring isomorphism $S_{\mathfrak{p}} \simeq+* \mathcal{O}_{\mathfrak{P}}$ for a prime
ideal $\mathfrak{P}$ of $\mathcal{O}$ not containing $\mathfrak{f}(S, \mathcal{O})$ and lying over
a prime ideal $\mathfrak{p}$ of $S$. -/
noncomputable def localizationAtPrimeEquivOfNotConductorIdealLe
    {S : Subalgebra Z O} {P : Ideal O} [P.IsPrime] (hP : ¬ S.conductorIdeal ≤ P)
    (p : Ideal S) [p.IsPrime] [P.LiesOver p] :
    Localization.AtPrime p ≃+* Localization.AtPrime P :=
  RingEquiv.ofBijective
    (Localization.localRingHom p P (algebraMap S O) (P.over_def p))
    (localRingHom_bijective_of_not_conductorIdeal_le hP p)

/-- Definitional characterization of `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe`. -/
lemma localizationAtPrimeEquivOfNotConductorIdealLe_def
    {S : Subalgebra Z O} {P : Ideal O} [P.IsPrime] (hP : ¬ S.conductorIdeal ≤ P)
    (p : Ideal S) [p.IsPrime] [P.LiesOver p] :
    localizationAtPrimeEquivOfNotConductorIdealLe hP p =
      RingEquiv.ofBijective
        (Localization.localRingHom p P (algebraMap S O) (P.over_def p))
        (localRingHom_bijective_of_not_conductorIdeal_le hP p) := rfl

/-- Evaluating `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe` applies
`Localization.localRingHom` along `algebraMap S O`. -/
@[simp, grind =] lemma localizationAtPrimeEquivOfNotConductorIdealLe_apply
    {S : Subalgebra Z O} {P : Ideal O} [P.IsPrime] (hP : ¬ S.conductorIdeal ≤ P)
    (p : Ideal S) [p.IsPrime] [P.LiesOver p] (x : Localization.AtPrime p) :
    localizationAtPrimeEquivOfNotConductorIdealLe hP p x =
      Localization.localRingHom p P (algebraMap S O) (P.over_def p) x := rfl

/-- Evaluating the inverse of `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe` on the
image of $x \in S_{\mathfrak{p}}$ under `Localization.localRingHom` recovers $x$. -/
@[simp, grind =] lemma localizationAtPrimeEquivOfNotConductorIdealLe_symm_localRingHom
    {S : Subalgebra Z O} {P : Ideal O} [P.IsPrime] (hP : ¬ S.conductorIdeal ≤ P)
    (p : Ideal S) [p.IsPrime] [P.LiesOver p] (x : Localization.AtPrime p) :
    (localizationAtPrimeEquivOfNotConductorIdealLe hP p).symm
        (Localization.localRingHom p P (algebraMap S O) (P.over_def p) x) = x :=
  (localizationAtPrimeEquivOfNotConductorIdealLe hP p).symm_apply_apply x

/-- Evaluating the inverse of `Subalgebra.localizationAtPrimeEquivOfNotConductorIdealLe` on the
image of $s \in S$ in $\mathcal{O}_{\mathfrak{P}}$ recovers the image of $s$ in
$S_{\mathfrak{p}}$. -/
@[simp, grind =] lemma localizationAtPrimeEquivOfNotConductorIdealLe_symm_algebraMap
    {S : Subalgebra Z O} {P : Ideal O} [P.IsPrime] (hP : ¬ S.conductorIdeal ≤ P)
    (p : Ideal S) [p.IsPrime] [P.LiesOver p] (s : S) :
    (localizationAtPrimeEquivOfNotConductorIdealLe hP p).symm
        (algebraMap O (Localization.AtPrime P) (s : O)) =
      algebraMap S (Localization.AtPrime p) s := by
  have hs : (algebraMap O (Localization.AtPrime P)) (s : O) =
      Localization.localRingHom p P (algebraMap S O) (P.over_def p)
        (algebraMap S (Localization.AtPrime p) s) :=
    (Localization.localRingHom_to_map p P (algebraMap S O) (P.over_def p) s).symm
  rw [hs]
  exact localizationAtPrimeEquivOfNotConductorIdealLe_symm_localRingHom hP p _

end ConductorLocalization

section ConductorUnitQuotient

variable {Z O : Type*} [CommRing Z] [CommRing O] [Algebra Z O]

/-- Canonical ring homomorphism $S \mathbin{/} (I \cap S) \to \mathcal{O} \mathbin{/} I$ induced by
the inclusion of a $Z$-subalgebra $S \subseteq \mathcal{O}$ over a commutative ring $Z$ for an
ideal $I \subseteq \mathcal{O}$. -/
def quotientComapToQuotientRingHom (S : Subalgebra Z O) (I : Ideal O) :
    (S ⧸ I.comap (algebraMap S O)) →+* (O ⧸ I) :=
  Ideal.quotientMap I (algebraMap S O) le_rfl

/-- Definitional characterization of `Subalgebra.quotientComapToQuotientRingHom`. -/
lemma quotientComapToQuotientRingHom_def (S : Subalgebra Z O) (I : Ideal O) :
    S.quotientComapToQuotientRingHom I = Ideal.quotientMap I (algebraMap S O) le_rfl := rfl

/-- Evaluation of `Subalgebra.quotientComapToQuotientRingHom` on residue classes. -/
@[simp, grind =] lemma quotientComapToQuotientRingHom_mk (S : Subalgebra Z O) (I : Ideal O)
    (s : S) :
    S.quotientComapToQuotientRingHom I (Ideal.Quotient.mk (I.comap (algebraMap S O)) s) =
      Ideal.Quotient.mk I (s : O) := rfl

/-- The induced ring homomorphism $S \mathbin{/} (I \cap S) \to \mathcal{O} \mathbin{/} I$ is
injective. -/
theorem quotientComapToQuotientRingHom_injective (S : Subalgebra Z O) (I : Ideal O) :
    Function.Injective (S.quotientComapToQuotientRingHom I) :=
  Ideal.quotientMap_injective

/-- The induced group homomorphism on unit groups
$(S \mathbin{/} (I \cap S))^\times \to (\mathcal{O} \mathbin{/} I)^\times$ is injective. -/
theorem unitsMap_quotientComapToQuotientRingHom_injective (S : Subalgebra Z O) (I : Ideal O) :
    Function.Injective (Units.map (S.quotientComapToQuotientRingHom I :
      (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))) :=
  Units.map_injective (S.quotientComapToQuotientRingHom_injective I)

/-- For any ideal $I \subseteq \mathcal{O}$, if $u \in \mathcal{O}^\times$ belongs to the image of
$S^\times \to \mathcal{O}^\times$, then its reduction in $(\mathcal{O} \mathbin{/} I)^\times$
belongs to the image of $(S \mathbin{/} (I \cap S))^\times \to
(\mathcal{O} \mathbin{/} I)^\times$. -/
theorem unitsMap_quotientMk_mem_range_of_mem_range (S : Subalgebra Z O) (I : Ideal O) {u : Oˣ}
    (hu : u ∈ (Units.map (algebraMap S O : S →* O)).range) :
    Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u ∈
      (Units.map (S.quotientComapToQuotientRingHom I :
        (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range := by
  rcases hu with ⟨v, rfl⟩
  exact ⟨Units.map (Ideal.Quotient.mk (I.comap (algebraMap S O)) : S →* _) v, by ext; rfl⟩

/-- For any ideal $I \le \mathfrak{f}(S, \mathcal{O})$, a unit $u \in \mathcal{O}^\times$ belongs
to the image of $S^\times \to \mathcal{O}^\times$ iff its reduction in
$(\mathcal{O} \mathbin{/} I)^\times$ belongs to the image of
$(S \mathbin{/} (I \cap S))^\times \to (\mathcal{O} \mathbin{/} I)^\times$. -/
theorem mem_range_unitsMap_iff_of_le_conductorIdeal (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal) (u : Oˣ) :
    u ∈ (Units.map (algebraMap S O : S →* O)).range ↔
      Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u ∈
        (Units.map (S.quotientComapToQuotientRingHom I :
          (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range := by
  refine ⟨S.unitsMap_quotientMk_mem_range_of_mem_range I, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨s₁, hs₁⟩ := Ideal.Quotient.mk_surjective (w : S ⧸ I.comap (algebraMap S O))
  obtain ⟨s₂, hs₂⟩ := Ideal.Quotient.mk_surjective (↑w⁻¹ : S ⧸ I.comap (algebraMap S O))
  have hval : Ideal.Quotient.mk I (u : O) =
      S.quotientComapToQuotientRingHom I (w : S ⧸ I.comap (algebraMap S O)) :=
    congr_arg Units.val hw.symm
  have hinv : Ideal.Quotient.mk I (↑u⁻¹ : O) =
      S.quotientComapToQuotientRingHom I (↑w⁻¹ : S ⧸ I.comap (algebraMap S O)) :=
    congr_arg Units.val (congr_arg Inv.inv hw.symm)
  have h₁ : (u : O) - s₁ ∈ I := by
    rw [← Ideal.Quotient.eq, hval, ← hs₁, quotientComapToQuotientRingHom_mk]
  have h₂ : (↑u⁻¹ : O) - s₂ ∈ I := by
    rw [← Ideal.Quotient.eq, hinv, ← hs₂, quotientComapToQuotientRingHom_mk]
  have hu_mem : (u : O) ∈ S := by
    simpa only [mul_one, add_sub_cancel] using S.add_mem s₁.property (hI h₁ 1)
  have huinv_mem : (↑u⁻¹ : O) ∈ S := by
    simpa only [mul_one, add_sub_cancel] using S.add_mem s₂.property (hI h₂ 1)
  exact ⟨⟨⟨u, hu_mem⟩, ⟨↑u⁻¹, huinv_mem⟩, Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩,
    Units.ext rfl⟩

/-- Composite group homomorphism $\mathcal{O}^\times \to (\mathcal{O} \mathbin{/} I)^\times \to
(\mathcal{O} \mathbin{/} I)^\times \mathbin{/} \mathrm{im}((S \mathbin{/} (I \cap S))^\times)$
induced by reduction modulo $I$. -/
def unitQuotientHom (S : Subalgebra Z O) (I : Ideal O) :
    Oˣ →* (O ⧸ I)ˣ ⧸ (Units.map (S.quotientComapToQuotientRingHom I :
      (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range :=
  (QuotientGroup.mk' (Units.map (S.quotientComapToQuotientRingHom I :
    (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range).comp
    (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I))

/-- Definitional characterization of `Subalgebra.unitQuotientHom`. -/
lemma unitQuotientHom_def (S : Subalgebra Z O) (I : Ideal O) :
    S.unitQuotientHom I =
      (QuotientGroup.mk' (Units.map (S.quotientComapToQuotientRingHom I :
        (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range).comp
        (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I)) := rfl

/-- Evaluation of `Subalgebra.unitQuotientHom` on a unit $u \in \mathcal{O}^\times$. -/
@[simp, grind =] lemma unitQuotientHom_apply (S : Subalgebra Z O) (I : Ideal O) (u : Oˣ) :
    S.unitQuotientHom I u =
      QuotientGroup.mk (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u) := rfl

/-- When $I \le \mathfrak{f}(S, \mathcal{O})$, the kernel of `Subalgebra.unitQuotientHom` equals
the image of $S^\times \to \mathcal{O}^\times$. -/
theorem ker_unitQuotientHom_of_le_conductorIdeal (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal) :
    (S.unitQuotientHom I).ker = (Units.map (algebraMap S O : S →* O)).range := by
  ext u
  rw [MonoidHom.mem_ker, unitQuotientHom_apply, QuotientGroup.eq_one_iff,
    S.mem_range_unitsMap_iff_of_le_conductorIdeal hI]

/-- When $I \le \mathfrak{f}(S, \mathcal{O})$, reduction modulo $I$ descends to a canonical
injective group homomorphism $\mathcal{O}^\times \mathbin{/} \mathrm{im}(S^\times) \to
(\mathcal{O} \mathbin{/} I)^\times \mathbin{/} \mathrm{im}((S \mathbin{/} (I \cap S))^\times)$. -/
def unitQuotientInjectiveHom (S : Subalgebra Z O) {I : Ideal O} (hI : I ≤ S.conductorIdeal) :
    Oˣ ⧸ (Units.map (algebraMap S O : S →* O)).range →*
      (O ⧸ I)ˣ ⧸ (Units.map (S.quotientComapToQuotientRingHom I :
        (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range :=
  QuotientGroup.lift (Units.map (algebraMap S O : S →* O)).range (S.unitQuotientHom I)
    fun _ hu ↦ (S.ker_unitQuotientHom_of_le_conductorIdeal hI).symm ▸ hu

/-- Definitional characterization of `Subalgebra.unitQuotientInjectiveHom`. -/
lemma unitQuotientInjectiveHom_def (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal) :
    S.unitQuotientInjectiveHom hI =
      QuotientGroup.lift (Units.map (algebraMap S O : S →* O)).range (S.unitQuotientHom I)
        (fun _ hu ↦ (S.ker_unitQuotientHom_of_le_conductorIdeal hI).symm ▸ hu) := rfl

/-- Evaluation of `Subalgebra.unitQuotientInjectiveHom` on the coset of $u \in
\mathcal{O}^\times$. -/
@[simp, grind =] lemma unitQuotientInjectiveHom_mk (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal) (u : Oˣ) :
    S.unitQuotientInjectiveHom hI (QuotientGroup.mk u) = S.unitQuotientHom I u := rfl

/-- Injectivity of `Subalgebra.unitQuotientInjectiveHom` when
$I \le \mathfrak{f}(S, \mathcal{O})$. -/
theorem unitQuotientInjectiveHom_injective (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal) :
    Function.Injective (S.unitQuotientInjectiveHom hI) := by
  intro a b hab
  induction a using QuotientGroup.induction_on with | H u =>
  induction b using QuotientGroup.induction_on with | H v =>
  rw [QuotientGroup.eq, ← S.ker_unitQuotientHom_of_le_conductorIdeal hI, MonoidHom.mem_ker,
    map_mul, map_inv, inv_mul_eq_one]
  exact hab

/-- When $I \le \mathfrak{f}(S, \mathcal{O})$ and the unit reduction map $\mathcal{O}^\times \to
(\mathcal{O} \mathbin{/} I)^\times$ is surjective, `Subalgebra.unitQuotientInjectiveHom` upgrades to
a canonical multiplicative equivalence
$\mathcal{O}^\times \mathbin{/} \mathrm{im}(S^\times) \simeq*
(\mathcal{O} \mathbin{/} I)^\times \mathbin{/} \mathrm{im}((S \mathbin{/} (I \cap S))^\times)$. -/
noncomputable def unitQuotientMulEquiv (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal)
    (hsurj : Function.Surjective (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I))) :
    Oˣ ⧸ (Units.map (algebraMap S O : S →* O)).range ≃*
      (O ⧸ I)ˣ ⧸ (Units.map (S.quotientComapToQuotientRingHom I :
        (S ⧸ I.comap (algebraMap S O)) →* (O ⧸ I))).range :=
  MulEquiv.ofBijective (S.unitQuotientInjectiveHom hI)
    ⟨S.unitQuotientInjectiveHom_injective hI, fun q ↦ by
      induction q using Quotient.inductionOn with | h w =>
      obtain ⟨u, rfl⟩ := hsurj w
      exact ⟨QuotientGroup.mk u, rfl⟩⟩

/-- Definitional characterization of `Subalgebra.unitQuotientMulEquiv`. -/
lemma unitQuotientMulEquiv_def (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal)
    (hsurj : Function.Surjective (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I))) :
    S.unitQuotientMulEquiv hI hsurj =
      MulEquiv.ofBijective (S.unitQuotientInjectiveHom hI)
        ⟨S.unitQuotientInjectiveHom_injective hI, fun q ↦ by
          induction q using Quotient.inductionOn with | h w =>
          obtain ⟨u, rfl⟩ := hsurj w
          exact ⟨QuotientGroup.mk u, rfl⟩⟩ := rfl

/-- Forward evaluation of `Subalgebra.unitQuotientMulEquiv` via
`Subalgebra.unitQuotientInjectiveHom`. -/
@[simp, grind =] lemma unitQuotientMulEquiv_apply (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal)
    (hsurj : Function.Surjective (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I)))
    (q : Oˣ ⧸ (Units.map (algebraMap S O : S →* O)).range) :
    S.unitQuotientMulEquiv hI hsurj q = S.unitQuotientInjectiveHom hI q := rfl

/-- Inverse evaluation of `Subalgebra.unitQuotientMulEquiv` on classes induced by units of
$\mathcal{O}$. -/
@[simp, grind =] lemma unitQuotientMulEquiv_symm_mk (S : Subalgebra Z O) {I : Ideal O}
    (hI : I ≤ S.conductorIdeal)
    (hsurj : Function.Surjective (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I))) (u : Oˣ) :
    (S.unitQuotientMulEquiv hI hsurj).symm
        (QuotientGroup.mk (Units.map (Ideal.Quotient.mk I : O →* O ⧸ I) u)) =
      QuotientGroup.mk u := by
  apply (S.unitQuotientMulEquiv hI hsurj).injective
  rw [MulEquiv.apply_symm_apply]
  rfl

end ConductorUnitQuotient

end Subalgebra
