module

public import PaperLib.GroupTheory.Semigroup.RegularStar
public import PaperLib.GroupTheory.Semigroup.Stability

/-!
# Regular $*$-Semigroup Friendliness, Idempotent Factorization, and Projection Conjugation

Complementary infrastructure for regular $*$-semigroups (`RegularStarSemigroup`), building on
`PaperLib.GroupTheory.Semigroup.RegularStar` and `PaperLib.GroupTheory.Semigroup.Stability`:
opposite regular $*$-semigroup instances, Green's $\mathcal{R}$- and $\mathcal{L}$-class
uniqueness of projections via $a a^*$ and $a^* a$, the general semigroup friendliness relation
`Semigroup.AreFriendly` ($\mathcal{F}$) and preorder `Semigroup.FriendlyLE` ($\le_{\mathcal{F}}$),
five-way TFAE characterization via subgroup sets $R_p \cap L_q$, unique friendly projection
factorization $(e e^*, e^* e)$ of any idempotent $e$, the bundled projection-algebra operation
`RegularStarSemigroup.projConj` on `RegularStarSemigroup.projections S`, preorder characterizations,
`Semigroup.RectangularStarBand`, and `[Nontrivial]` non-vacuity and separation witnesses.

## Main declarations

- `RegularStarSemigroup.instMulOpposite`,
  `RegularStarSemigroup.projections_eq_idempotents`,
  `RegularStarSemigroup.eq_mul_star_of_mem_projections_of_greenR`,
  `RegularStarSemigroup.eq_star_mul_of_mem_projections_of_greenL`,
  `RegularStarSemigroup.existsUnique_mem_projections_greenR`,
  `RegularStarSemigroup.existsUnique_mem_projections_greenL`,
  `RegularStarSemigroup.mul_isIdempotentElem_of_mem_projections`.
- `Semigroup.AreFriendly`, `Semigroup.FriendlyLE`,
  `Semigroup.areFriendly_iff_friendlyLE_and_friendlyLE_symm`,
  `RegularStarSemigroup.areFriendly_iff_projFriend`,
  `RegularStarSemigroup.areFriendly_iff_greenR_and_greenL`,
  `RegularStarSemigroup.areFriendly_iff_mul_mem_greenRClass_inter_greenLClass`,
  `RegularStarSemigroup.areFriendly_iff_isSubgroupSet_greenRClass_inter_greenLClass`,
  `RegularStarSemigroup.areFriendly_tfae`,
  `RegularStarSemigroup.existsUnique_pair_projections_areFriendly_mul_eq`.
- `RegularStarSemigroup.mul_star_mem_projections_mul`,
  `RegularStarSemigroup.projConj`, `RegularStarSemigroup.projConj_self`,
  `RegularStarSemigroup.projConj_projConj_self`, `RegularStarSemigroup.projConj_projConj_left`,
  `RegularStarSemigroup.friendlyLE_iff_areFriendly_conj`,
  `RegularStarSemigroup.friendlyLE_iff_greenR_mul`,
  `RegularStarSemigroup.friendlyLE_iff_greenL_mul`,
  `RegularStarSemigroup.areFriendly_iff_greenR_mul_greenL`.
- `Semigroup.RectangularStarBand`, `RegularStarSemigroup.exists_nontrivial_witnesses`.
-/

@[expose] public section

/-! ### 1. Opposite Instance and Projection Uniqueness in Green's Classes -/

namespace RegularStarSemigroup

open Semigroup

/-- The opposite semigroup of a regular $*$-semigroup is a regular $*$-semigroup. -/
instance instMulOpposite (S : Type*) [RegularStarSemigroup S] : RegularStarSemigroup Sᵐᵒᵖ where
  mul_star_mul_self a := MulOpposite.unop_injective (by
    simpa only [MulOpposite.unop_mul, MulOpposite.unop_star, mul_assoc] using
      mul_star_mul_self a.unop)

/-- In an inverse semigroup, the set of projections coincides with the set of idempotents. -/
theorem projections_eq_idempotents (S : Type*) [InverseSemigroup S] :
    projections S = InverseSemigroup.idempotents S :=
  Set.ext fun _ ↦ ⟨fun he ↦ he.1, fun he ↦
    ⟨InverseSemigroup.mem_idempotents_iff_isIdempotentElem.mp he,
      InverseSemigroup.star_eq_self_of_mem_idempotents he⟩⟩

section ProjectionsAndGreen

variable {S : Type*} [RegularStarSemigroup S]

/-- Every projection $\mathcal{R}$-related to $a$ equals $a a^*$. -/
theorem eq_mul_star_of_mem_projections_of_greenR {a p : S} (hp : p ∈ projections S)
    (hR : GreenR p a) : p = a * star a := by
  have hpa : p * a = a := hp.isIdempotentElem.mul_eq_right_of_greenRLE hR.2
  have haap : (a * star a) * p = p :=
    (mul_star_self_mem_projections a).isIdempotentElem.mul_eq_right_of_greenRLE
      (hR.1.trans (greenR_mul_star_self a).1)
  calc
    p = star p := hp.2.symm
    _ = star ((a * star a) * p) := by rw [haap]
    _ = star p * star (a * star a) := star_mul _ _
    _ = p * (a * star a) := by rw [hp.2, (mul_star_self_mem_projections a).2]
    _ = (p * a) * star a := (mul_assoc _ _ _).symm
    _ = a * star a := by rw [hpa]

/-- Every projection $\mathcal{L}$-related to $a$ equals $a^* a$. -/
theorem eq_star_mul_of_mem_projections_of_greenL {a p : S} (hp : p ∈ projections S)
    (hL : GreenL p a) : p = star a * a := by
  have hap : a * p = a := hp.isIdempotentElem.mul_eq_left_of_greenLLE hL.2
  have hpaa : p * (star a * a) = p :=
    (star_mul_self_mem_projections a).isIdempotentElem.mul_eq_left_of_greenLLE
      (hL.1.trans (greenL_star_mul_self a).1)
  calc
    p = star p := hp.2.symm
    _ = star (p * (star a * a)) := by rw [hpaa]
    _ = star (star a * a) * star p := star_mul _ _
    _ = (star a * a) * p := by rw [(star_mul_self_mem_projections a).2, hp.2]
    _ = star a * (a * p) := mul_assoc _ _ _
    _ = star a * a := by rw [hap]

/-- For every $a \in S$, $a a^*$ is the unique projection $\mathcal{R}$-related to $a$. -/
theorem existsUnique_mem_projections_greenR (a : S) :
    ∃! p : S, p ∈ projections S ∧ GreenR p a :=
  ⟨a * star a, ⟨mul_star_self_mem_projections a, (greenR_mul_star_self a).symm⟩,
    fun _ ⟨hp, hR⟩ ↦ eq_mul_star_of_mem_projections_of_greenR hp hR⟩

/-- For every $a \in S$, $a^* a$ is the unique projection $\mathcal{L}$-related to $a$. -/
theorem existsUnique_mem_projections_greenL (a : S) :
    ∃! p : S, p ∈ projections S ∧ GreenL p a :=
  ⟨star a * a, ⟨star_mul_self_mem_projections a, (greenL_star_mul_self a).symm⟩,
    fun _ ⟨hp, hL⟩ ↦ eq_star_mul_of_mem_projections_of_greenL hp hL⟩

/-- The product of any two projections in a regular $*$-semigroup is idempotent. -/
theorem mul_isIdempotentElem_of_mem_projections {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : IsIdempotentElem (p * q) :=
  mul_mem_idempotents_of_mem_projections hp hq

end ProjectionsAndGreen

end RegularStarSemigroup

/-! ### 3. Friendliness, Friendliness Preorder, and Idempotent Factorization -/

namespace Semigroup

section FriendlinessDefs

variable {S : Type*} [Semigroup S]

/-- Two elements $p, q \in S$ are *friendly* (written $p \mathrel{\mathcal{F}} q$) if
$p q p = p$ and $q p q = q$. -/
def AreFriendly (p q : S) : Prop := p * q * p = p ∧ q * p * q = q

/-- Definitional unfolding of `Semigroup.AreFriendly`. -/
lemma areFriendly_def (p q : S) : AreFriendly p q = (p * q * p = p ∧ q * p * q = q) := rfl

/-- Simp characterization of `Semigroup.AreFriendly`. -/
@[simp, grind =]
theorem areFriendly_iff {p q : S} : AreFriendly p q ↔ p * q * p = p ∧ q * p * q = q := Iff.rfl

/-- Symmetry of `Semigroup.AreFriendly`. -/
@[symm]
theorem AreFriendly.symm {p q : S} (h : AreFriendly p q) : AreFriendly q p := ⟨h.2, h.1⟩

/-- Friendly elements form a semigroup inverse pair. -/
theorem AreFriendly.isSemigroupInverse {p q : S} (h : AreFriendly p q) :
    IsSemigroupInverse p q := h

/-- Every idempotent element is friendly to itself. -/
theorem _root_.IsIdempotentElem.areFriendly_self {p : S} (hp : IsIdempotentElem p) :
    AreFriendly p p :=
  ⟨by rw [hp.eq, hp.eq], by rw [hp.eq, hp.eq]⟩

/-- The *friendliness preorder* $p \le_{\mathcal{F}} q$ on $S$: $p q p = p$. -/
def FriendlyLE (p q : S) : Prop := p * q * p = p

/-- Definitional unfolding of `Semigroup.FriendlyLE`. -/
lemma friendlyLE_def (p q : S) : FriendlyLE p q = (p * q * p = p) := rfl

/-- Simp characterization of `Semigroup.FriendlyLE`. -/
@[simp, grind =]
theorem friendlyLE_iff {p q : S} : FriendlyLE p q ↔ p * q * p = p := Iff.rfl

/-- Reflexivity of `Semigroup.FriendlyLE` on idempotents. -/
theorem _root_.IsIdempotentElem.friendlyLE_self {p : S} (hp : IsIdempotentElem p) :
    FriendlyLE p p := by
  rw [friendlyLE_iff, hp.eq, hp.eq]

/-- Friendliness is the symmetric part of the friendliness preorder:
$\mathcal{F} = {\le_{\mathcal{F}}} \cap {\ge_{\mathcal{F}}}$. -/
theorem areFriendly_iff_friendlyLE_and_friendlyLE_symm {p q : S} :
    AreFriendly p q ↔ FriendlyLE p q ∧ FriendlyLE q p := Iff.rfl

end FriendlinessDefs

end Semigroup

namespace RegularStarSemigroup

open Semigroup

section FriendlinessAndFactorization

variable {S : Type*} [RegularStarSemigroup S]

/-- `Semigroup.AreFriendly` agrees with `RegularStarSemigroup.projFriend`. -/
theorem areFriendly_iff_projFriend {p q : S} : AreFriendly p q ↔ projFriend p q :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- Two projections $p, q \in P$ are friendly if and only if $p \mathrel{\mathcal{R}} p q$ and
$p q \mathrel{\mathcal{L}} q$. -/
theorem areFriendly_iff_greenR_and_greenL {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : AreFriendly p q ↔ GreenR p (p * q) ∧ GreenL (p * q) q := by
  refine ⟨fun h ↦ ⟨⟨⟨p, by rw [← WithOne.coe_mul, h.1]⟩, ⟨q, (WithOne.coe_mul p q).symm⟩⟩,
      ⟨⟨p, (WithOne.coe_mul p q).symm⟩, ⟨q, by rw [← WithOne.coe_mul, ← mul_assoc, h.2]⟩⟩⟩,
    fun ⟨hR, hL⟩ ↦ ?_⟩
  have hp_eq : p = p * q * p := by
    calc
      p = (p * q) * star (p * q) := eq_mul_star_of_mem_projections_of_greenR hp hR
      _ = p * (q * q) * p := by rw [star_mul, hq.2, hp.2]; simp only [mul_assoc]
      _ = p * q * p := by rw [hq.1]
  have hq_eq : q = q * p * q := by
    calc
      q = star (p * q) * (p * q) := eq_star_mul_of_mem_projections_of_greenL hq hL.symm
      _ = q * (p * p) * q := by rw [star_mul, hq.2, hp.2]; simp only [mul_assoc]
      _ = q * p * q := by rw [hp.1]
  exact ⟨hp_eq.symm, hq_eq.symm⟩

/-- Two projections $p, q \in P$ are friendly if and only if $p q \in R_p \cap L_q$. -/
theorem areFriendly_iff_mul_mem_greenRClass_inter_greenLClass {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : AreFriendly p q ↔ p * q ∈ greenRClass p ∩ greenLClass q := by
  rw [areFriendly_iff_greenR_and_greenL hp hq, Set.mem_inter_iff, mem_greenRClass_iff,
    mem_greenLClass_iff]
  exact and_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩ Iff.rfl

/-- When two projections $p, q \in P$ are friendly, $R_p \cap L_q$ coincides with the
$\mathcal{H}$-class $H_{p q}$. -/
theorem greenRClass_inter_greenLClass_eq_greenHClass_of_areFriendly {p q : S}
    (hp : p ∈ projections S) (hq : q ∈ projections S) (hF : AreFriendly p q) :
    greenRClass p ∩ greenLClass q = greenHClass (p * q) := by
  obtain ⟨hR, hL⟩ := (areFriendly_iff_greenR_and_greenL hp hq).mp hF
  exact Set.ext fun _ ↦
    ⟨fun ⟨hxR, hxL⟩ ↦ ⟨hxL.trans hL.symm, hxR.trans hR⟩,
      fun ⟨hxL, hxR⟩ ↦ ⟨hxR.trans hR.symm, hxL.trans hL⟩⟩

/-- Two projections $p, q \in P$ are friendly if and only if $R_p \cap L_q$ is a subgroup set. -/
theorem areFriendly_iff_isSubgroupSet_greenRClass_inter_greenLClass {p q : S}
    (hp : p ∈ projections S) (hq : q ∈ projections S) :
    AreFriendly p q ↔ IsSubgroupSet (greenRClass p ∩ greenLClass q) := by
  refine ⟨fun hF ↦ ?_, fun ⟨e, ⟨heR, heL⟩, he_idem, _, _, _⟩ ↦ ?_⟩
  · rw [greenRClass_inter_greenLClass_eq_greenHClass_of_areFriendly hp hq hF]
    exact isSubgroupSet_greenHClass_of_isIdempotentElem
      (mul_isIdempotentElem_of_mem_projections hp hq)
  · have hp_eq : p = e * star e := eq_mul_star_of_mem_projections_of_greenR hp heR.symm
    have hq_eq : q = star e * e := eq_star_mul_of_mem_projections_of_greenL hq heL.symm
    have hse : star e * star e = star e := by rw [← star_mul, he_idem.eq]
    have hpq : p * q = e := by
      calc p * q = (e * star e) * (star e * e) := by rw [hp_eq, hq_eq]
        _ = e * (star e * star e) * e := by simp only [mul_assoc]
        _ = e * star e * e := by rw [hse]
        _ = e := mul_star_mul_self e
    exact (areFriendly_iff_mul_mem_greenRClass_inter_greenLClass hp hq).mpr ⟨hpq ▸ heR, hpq ▸ heL⟩

/-- Five-way equivalence for friendliness of two projections $p, q \in P$. -/
theorem areFriendly_tfae {p q : S} (hp : p ∈ projections S) (hq : q ∈ projections S) :
    List.TFAE
      [AreFriendly p q,
        GreenR p (p * q) ∧ GreenL (p * q) q,
        p * q ∈ greenRClass p ∩ greenLClass q,
        IsSubgroupSet (greenRClass p ∩ greenLClass q),
        IsSubgroupSet (greenRClass p ∩ greenLClass q) ∧
          (∀ x ∈ greenRClass p ∩ greenLClass q, (p * q) * x = x ∧ x * (p * q) = x)] := by
  tfae_have 1 ↔ 2 := areFriendly_iff_greenR_and_greenL hp hq
  tfae_have 1 ↔ 3 := areFriendly_iff_mul_mem_greenRClass_inter_greenLClass hp hq
  tfae_have 1 ↔ 4 := areFriendly_iff_isSubgroupSet_greenRClass_inter_greenLClass hp hq
  tfae_have 5 → 4 := And.left
  tfae_have 1 → 5 := fun hF ↦ by
    have hG : IsSubgroupSet (greenRClass p ∩ greenLClass q) :=
      (areFriendly_iff_isSubgroupSet_greenRClass_inter_greenLClass hp hq).mp hF
    refine ⟨hG, fun x hx ↦ ?_⟩
    rw [greenRClass_inter_greenLClass_eq_greenHClass_of_areFriendly hp hq hF,
      mem_greenHClass_iff] at hx
    have hidem := mul_isIdempotentElem_of_mem_projections hp hq
    exact ⟨hidem.mul_eq_right_of_greenRLE hx.greenR.1,
      hidem.mul_eq_left_of_greenLLE hx.greenL.1⟩
  tfae_finish

/-- Characterization of projection pairs $(p, q)$ that are friendly: $p, q \in P$ and
$p \mathcal{F} q$ iff $p, q \in P$, $p \mathrel{\mathcal{R}} p q \mathrel{\mathcal{L}} q$, and
$(p q)^2 = p q$. -/
theorem mem_projections_and_areFriendly_iff {p q : S} :
    (p ∈ projections S ∧ q ∈ projections S ∧ AreFriendly p q) ↔
      (p ∈ projections S ∧ q ∈ projections S ∧
        GreenR p (p * q) ∧ GreenL (p * q) q ∧ IsIdempotentElem (p * q)) :=
  ⟨fun ⟨hp, hq, hF⟩ ↦ ⟨hp, hq, (areFriendly_iff_greenR_and_greenL hp hq).mp hF |>.1,
      (areFriendly_iff_greenR_and_greenL hp hq).mp hF |>.2,
      mul_isIdempotentElem_of_mem_projections hp hq⟩,
    fun ⟨hp, hq, hR, hL, _⟩ ↦ ⟨hp, hq, (areFriendly_iff_greenR_and_greenL hp hq).mpr ⟨hR, hL⟩⟩⟩

/-- For any idempotent $e \in S$, $(e e^*) (e^* e) = e$. -/
theorem mul_star_mul_star_mul_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    (e * star e) * (star e * e) = e := by
  have hse : star e * star e = star e := by rw [← star_mul, he.eq]
  calc
    (e * star e) * (star e * e) = e * (star e * star e) * e := by simp only [mul_assoc]
    _ = e * star e * e := by rw [hse]
    _ = e := mul_star_mul_self e

/-- For any idempotent $e \in S$, the projections $e e^*$ and $e^* e$ are friendly. -/
theorem areFriendly_mul_star_star_mul_of_isIdempotentElem {e : S} (he : IsIdempotentElem e) :
    AreFriendly (e * star e) (star e * e) := by
  have hprod := mul_star_mul_star_mul_of_isIdempotentElem he
  refine ⟨?_, ?_⟩
  · calc
      (e * star e) * (star e * e) * (e * star e) = e * (e * star e) := by rw [hprod]
      _ = (e * e) * star e := (mul_assoc _ _ _).symm
      _ = e * star e := by rw [he.eq]
  · calc
      (star e * e) * (e * star e) * (star e * e) = (star e * e) * e := by
        rw [mul_assoc (star e * e) (e * star e) (star e * e), hprod]
      _ = star e * (e * e) := mul_assoc _ _ _
      _ = star e * e := by rw [he.eq]

/-- Uniqueness of the friendly projection factorization $e = p q$ of an idempotent $e \in S$. -/
theorem eq_mul_star_and_star_mul_of_isIdempotentElem {e p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) (hF : AreFriendly p q) (heq : e = p * q) :
    p = e * star e ∧ q = star e * e := by
  obtain ⟨hR, hL⟩ := (areFriendly_iff_greenR_and_greenL hp hq).mp hF
  rw [← heq] at hR hL
  exact ⟨eq_mul_star_of_mem_projections_of_greenR hp hR,
    eq_star_mul_of_mem_projections_of_greenL hq hL.symm⟩

/-- For any idempotent $e \in S$, $(e e^*, e^* e)$ is the unique pair of friendly projections
$(p, q)$ satisfying $e = p q$. -/
theorem existsUnique_pair_projections_areFriendly_mul_eq {e : S} (he : IsIdempotentElem e) :
    ∃! pq : S × S, pq.1 ∈ projections S ∧ pq.2 ∈ projections S ∧
      AreFriendly pq.1 pq.2 ∧ e = pq.1 * pq.2 := by
  refine ⟨(e * star e, star e * e),
    ⟨mul_star_self_mem_projections e, star_mul_self_mem_projections e,
      areFriendly_mul_star_star_mul_of_isIdempotentElem he,
      (mul_star_mul_star_mul_of_isIdempotentElem he).symm⟩,
    fun ⟨p, q⟩ ⟨hp, hq, hF, heq⟩ ↦ ?_⟩
  obtain ⟨hp_eq, hq_eq⟩ := eq_mul_star_and_star_mul_of_isIdempotentElem hp hq hF heq
  exact Prod.ext hp_eq hq_eq

end FriendlinessAndFactorization

/-! ### 4. Conjugation Action, Projection Algebra, and Friendliness Preorder Laws -/

section ConjugationAndProjectionAlgebra

variable {S : Type*} [RegularStarSemigroup S]

/-- For $a \in S$ and a projection $p \in P$, the conjugate $a p a^*$ is a projection. -/
theorem mul_star_mem_projections_mul (a : S) {p : S} (hp : p ∈ projections S) :
    a * p * star a ∈ projections S := by
  simpa only [star_star] using conj_mem_projections (star a) hp

/-- The projection-algebra binary operation $\theta_p(q) = p q p$ on `projections S`. -/
def projConj (p q : projections S) : projections S :=
  ⟨p.val * q.val * p.val, projOp_mem_projections p.property q.property⟩

/-- Definitional unfolding of `RegularStarSemigroup.projConj`. -/
lemma projConj_def (p q : projections S) :
    projConj p q = ⟨p.val * q.val * p.val, projOp_mem_projections p.property q.property⟩ := rfl

/-- Coercion to $S$ of `RegularStarSemigroup.projConj p q`. -/
@[simp, grind =]
theorem coe_projConj (p q : projections S) : (projConj p q : S) = p.val * q.val * p.val := rfl

/-- Applying `projConj` to identical projections returns the same projection. -/
@[simp]
theorem projConj_self (p : projections S) : projConj p p = p :=
  Subtype.ext (by simp only [coe_projConj, p.property.1])

/-- Applying `projConj p` is idempotent: `projConj p (projConj p q) = projConj p q`. -/
@[simp]
theorem projConj_projConj_self (p q : projections S) :
    projConj p (projConj p q) = projConj p q :=
  Subtype.ext (by
    simp only [coe_projConj, mul_assoc, p.property.1]
    rw [← mul_assoc p.val p.val, p.property.1])

/-- Right absorption in `projConj`: `projConj (projConj p q) p = projConj p q`. -/
@[simp]
theorem projConj_projConj_left (p q : projections S) :
    projConj (projConj p q) p = projConj p q :=
  Subtype.ext (by
    calc
      (p.val * q.val * p.val) * p.val * (p.val * q.val * p.val) =
          (p.val * q.val * (p.val * p.val)) * (p.val * q.val * p.val) := by simp only [mul_assoc]
      _ = (p.val * q.val * p.val) * (p.val * q.val * p.val) := by rw [p.property.1]
      _ = p.val * q.val * p.val := (projOp_mem_projections p.property q.property).1)

end ConjugationAndProjectionAlgebra

section FriendlyPreorderLaws

variable {S : Type*} [RegularStarSemigroup S]

/-- For projections $p, q \in P$, $p \le_{\mathcal{F}} q$ if and only if $p \mathrel{\mathcal{F}}
q p q$. -/
theorem friendlyLE_iff_areFriendly_conj {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : FriendlyLE p q ↔ AreFriendly p (q * p * q) := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · rw [friendlyLE_iff] at h
    calc
      p * (q * p * q) * p = (p * q * p) * q * p := by simp only [mul_assoc]
      _ = p := by simp only [h]
  · rw [friendlyLE_iff] at h
    calc
      (q * p * q) * p * (q * p * q) = q * ((p * q * p) * (q * p * q)) := by simp only [mul_assoc]
      _ = q * (p * (q * p * q)) := by rw [h]
      _ = q * ((p * q * p) * q) := by simp only [mul_assoc]
      _ = q * (p * q) := by rw [h]
      _ = q * p * q := (mul_assoc q p q).symm
  · have hpq_idem := mul_isIdempotentElem_of_mem_projections hp hq
    rw [friendlyLE_iff]
    calc
      p * q * p = ((p * q) * (p * q)) * p := by rw [hpq_idem.eq]
      _ = p * (q * p * q) * p := by simp only [mul_assoc]
      _ = p := h.1

/-- For projections $p, q \in P$, $p \le_{\mathcal{F}} q$ if and only if
$p q \mathrel{\mathcal{R}} p$. -/
theorem friendlyLE_iff_greenR_mul {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : FriendlyLE p q ↔ GreenR (p * q) p := by
  refine ⟨fun h ↦ ⟨⟨q, (WithOne.coe_mul p q).symm⟩, ⟨p, by rw [← WithOne.coe_mul, h]⟩⟩,
    fun hR ↦ ?_⟩
  rw [friendlyLE_iff]
  calc
    p * q * p = p * (q * q) * p := by rw [hq.1]
    _ = (p * q) * star (p * q) := by rw [star_mul, hq.2, hp.2]; simp only [mul_assoc]
    _ = p := (eq_mul_star_of_mem_projections_of_greenR hp hR.symm).symm

/-- For projections $p, q \in P$, $p \le_{\mathcal{F}} q$ if and only if
$q p \mathrel{\mathcal{L}} p$. -/
theorem friendlyLE_iff_greenL_mul {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : FriendlyLE p q ↔ GreenL (q * p) p := by
  refine ⟨fun h ↦ ⟨⟨q, (WithOne.coe_mul q p).symm⟩, ⟨p, by
      rw [← WithOne.coe_mul, ← mul_assoc, h]⟩⟩,
    fun hL ↦ ?_⟩
  rw [friendlyLE_iff]
  calc
    p * q * p = p * (q * q) * p := by rw [hq.1]
    _ = star (q * p) * (q * p) := by rw [star_mul, hp.2, hq.2]; simp only [mul_assoc]
    _ = p := (eq_star_mul_of_mem_projections_of_greenL hp hL.symm).symm

/-- For projections $p, q \in P$, $p \mathrel{\mathcal{F}} q$ if and only if
$p \mathrel{\mathcal{R}} p q \mathrel{\mathcal{L}} q$. -/
theorem areFriendly_iff_greenR_mul_greenL {p q : S} (hp : p ∈ projections S)
    (hq : q ∈ projections S) : AreFriendly p q ↔ GreenR p (p * q) ∧ GreenL (p * q) q :=
  areFriendly_iff_greenR_and_greenL hp hq

end FriendlyPreorderLaws

end RegularStarSemigroup

/-! ### 5. `[Nontrivial]` Non-Vacuity and Separation Witnesses -/

namespace Semigroup

/-- The square rectangular band $\alpha \times \alpha$ equipped with multiplication
$(i_1, j_1) * (i_2, j_2) = (i_1, j_2)$ and involution $(i, j)^* = (j, i)$. -/
@[ext]
structure RectangularStarBand (α : Type*) where
  /-- First coordinate of the pair. -/
  fst : α
  /-- Second coordinate of the pair. -/
  snd : α
  deriving DecidableEq

namespace RectangularStarBand

/-- Semigroup structure on `RectangularStarBand α` with $(i_1, j_1)(i_2, j_2) = (i_1, j_2)$. -/
instance instSemigroup (α : Type*) : Semigroup (RectangularStarBand α) where
  mul x y := ⟨x.fst, y.snd⟩
  mul_assoc _ _ _ := rfl

/-- `StarMul` structure on `RectangularStarBand α` with $(i, j)^* = (j, i)$. -/
instance instStarMul (α : Type*) : StarMul (RectangularStarBand α) where
  star x := ⟨x.snd, x.fst⟩
  star_involutive _ := rfl
  star_mul _ _ := rfl

/-- Regular $*$-semigroup structure on `RectangularStarBand α`. -/
instance instRegularStarSemigroup (α : Type*) :
    RegularStarSemigroup (RectangularStarBand α) where
  mul_star_mul_self _ := rfl

instance instNontrivial {α : Type*} [Nontrivial α] :
    Nontrivial (RectangularStarBand α) :=
  let ⟨a, b, hab⟩ := exists_pair_ne α
  ⟨⟨⟨a, a⟩, ⟨b, b⟩, fun h ↦ hab (congrArg fst h)⟩⟩

@[simp, grind =]
theorem mul_fst {α : Type*} (x y : RectangularStarBand α) : (x * y).fst = x.fst := rfl

@[simp, grind =]
theorem mul_snd {α : Type*} (x y : RectangularStarBand α) : (x * y).snd = y.snd := rfl

@[simp, grind =]
theorem star_fst {α : Type*} (x : RectangularStarBand α) : (star x).fst = x.snd := rfl

@[simp, grind =]
theorem star_snd {α : Type*} (x : RectangularStarBand α) : (star x).snd = x.fst := rfl

/-- Every element of `RectangularStarBand α` is idempotent. -/
theorem isIdempotentElem {α : Type*} (x : RectangularStarBand α) : IsIdempotentElem x := rfl

/-- Projections of `RectangularStarBand α` are precisely the diagonal pairs $(i, i)$. -/
@[grind =]
theorem mem_projections_iff {α : Type*} {x : RectangularStarBand α} :
    x ∈ RegularStarSemigroup.projections (RectangularStarBand α) ↔ x.snd = x.fst := by
  simp only [RegularStarSemigroup.mem_projections_iff, RectangularStarBand.ext_iff,
    mul_fst, mul_snd, star_fst, star_snd, and_self, true_and]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.symm⟩⟩

end RectangularStarBand

end Semigroup

namespace RegularStarSemigroup

open Semigroup

section Witnesses

/-- Wrapper equipping `Bool` with meet-semilattice multiplication and trivial involution. -/
private structure BoolMeetSemigroup where
  val : Bool
  deriving DecidableEq

private instance : Semigroup BoolMeetSemigroup where
  mul x y := ⟨x.val && y.val⟩
  mul_assoc x y z := by
    rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rcases z with ⟨_ | _⟩ <;> rfl

private instance : StarMul BoolMeetSemigroup where
  star x := x
  star_involutive _ := rfl
  star_mul x y := by rcases x with ⟨_ | _⟩ <;> rcases y with ⟨_ | _⟩ <;> rfl

private instance : RegularStarSemigroup BoolMeetSemigroup where
  mul_star_mul_self x := by rcases x with ⟨_ | _⟩ <;> rfl

private instance : Nontrivial BoolMeetSemigroup :=
  ⟨⟨⟨false⟩, ⟨true⟩, by decide⟩⟩

/-- Sandwich function on `Fin 3` over `ZMod 3` for a 3-by-3 Rees matrix regular $*$-semigroup. -/
private def reesSandwich (i j : Fin 3) : ZMod 3 :=
  match i, j with
  | 0, 1 => 1
  | 1, 2 => 1
  | 1, 0 => 2
  | 2, 1 => 2
  | _, _ => 0

private lemma reesSandwich_diag (i : Fin 3) : reesSandwich i i = 0 := by
  fin_cases i <;> rfl

private lemma reesSandwich_skew (i j : Fin 3) : reesSandwich j i = -reesSandwich i j := by
  fin_cases i <;> fin_cases j <;> decide

/-- Concrete 3-by-3 Rees matrix semigroup over `ZMod 3` witnessing non-idempotent products of
idempotents in a regular $*$-semigroup. -/
private structure ReesMatrix3 where
  row : Fin 3
  val : ZMod 3
  col : Fin 3
  deriving DecidableEq

private instance : Semigroup ReesMatrix3 where
  mul x y := ⟨x.row, x.val + reesSandwich x.col y.row + y.val, y.col⟩
  mul_assoc x y z := by
    change (⟨x.row, x.val + reesSandwich x.col y.row + y.val +
        reesSandwich y.col z.row + z.val, z.col⟩ : ReesMatrix3) =
      ⟨x.row, x.val + reesSandwich x.col y.row +
        (y.val + reesSandwich y.col z.row + z.val), z.col⟩
    rw [ReesMatrix3.mk.injEq]
    refine ⟨rfl, ?_, rfl⟩
    ac_rfl

private instance : StarMul ReesMatrix3 where
  star x := ⟨x.col, -x.val, x.row⟩
  star_involutive x := by
    rcases x with ⟨r, v, c⟩
    change (⟨r, - -v, c⟩ : ReesMatrix3) = _
    rw [neg_neg]
  star_mul x y := by
    change (⟨y.col, -(x.val + reesSandwich x.col y.row + y.val), x.row⟩ : ReesMatrix3) =
      ⟨y.col, -y.val + reesSandwich y.row x.col + -x.val, x.row⟩
    rw [reesSandwich_skew x.col y.row, neg_add, neg_add, ReesMatrix3.mk.injEq]
    refine ⟨rfl, ?_, rfl⟩
    ac_rfl

private instance : RegularStarSemigroup ReesMatrix3 where
  mul_star_mul_self x := by
    change (⟨x.row, x.val + reesSandwich x.col x.col + (-x.val) +
        reesSandwich x.row x.row + x.val, x.col⟩ : ReesMatrix3) = x
    simp only [reesSandwich_diag, add_zero, add_neg_cancel, zero_add]

private instance : Nontrivial ReesMatrix3 :=
  ⟨⟨⟨0, 0, 0⟩, ⟨0, 1, 0⟩, fun h ↦ by cases h⟩⟩

/-- Concrete `[Nontrivial]` non-vacuity and separation witnesses for regular $*$-semigroups:
1. On `RectangularStarBand (Fin 2)`: projections `(0, 0)` and `(1, 1)` are friendly with idempotent
   product `(0, 1)` that is not a projection (and `R_{(0,0)} ∩ L_{(1,1)}` is a subgroup set).
2. On `BoolMeetSemigroup`: `FriendlyLE` is not symmetric and two projections need not be friendly.
3. On `ReesMatrix3`: the product of two idempotents need not be idempotent. -/
theorem exists_nontrivial_witnesses :
    (∃ (S : Type) (_ : RegularStarSemigroup S) (_ : Nontrivial S) (p q : S),
        p ∈ projections S ∧ q ∈ projections S ∧ AreFriendly p q ∧
          IsIdempotentElem (p * q) ∧ p * q ∉ projections S ∧
          IsSubgroupSet (greenRClass p ∩ greenLClass q)) ∧
      (∃ (S : Type) (_ : RegularStarSemigroup S) (_ : Nontrivial S) (p q : S),
        p ∈ projections S ∧ q ∈ projections S ∧
          FriendlyLE p q ∧ ¬ FriendlyLE q p ∧ ¬ AreFriendly p q) ∧
      (∃ (S : Type) (_ : RegularStarSemigroup S) (_ : Nontrivial S) (e f : S),
        IsIdempotentElem e ∧ IsIdempotentElem f ∧ ¬ IsIdempotentElem (e * f)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨RectangularStarBand (Fin 2), inferInstance, inferInstance, ⟨0, 0⟩, ⟨1, 1⟩, ?_⟩
    have hp : (⟨0, 0⟩ : RectangularStarBand (Fin 2)) ∈ projections (RectangularStarBand (Fin 2)) :=
      RectangularStarBand.mem_projections_iff.mpr rfl
    have hq : (⟨1, 1⟩ : RectangularStarBand (Fin 2)) ∈ projections (RectangularStarBand (Fin 2)) :=
      RectangularStarBand.mem_projections_iff.mpr rfl
    have hF : AreFriendly (⟨0, 0⟩ : RectangularStarBand (Fin 2)) ⟨1, 1⟩ := ⟨rfl, rfl⟩
    exact ⟨hp, hq, hF, mul_isIdempotentElem_of_mem_projections hp hq,
      fun hmem ↦ by
        have h01 := RectangularStarBand.mem_projections_iff.mp hmem
        exact absurd h01 (by decide),
      (areFriendly_iff_isSubgroupSet_greenRClass_inter_greenLClass hp hq).mp hF⟩
  · refine ⟨BoolMeetSemigroup, inferInstance, inferInstance, ⟨false⟩, ⟨true⟩,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, fun h ↦ ?_, fun h ↦ ?_⟩
    · exact absurd (congrArg BoolMeetSemigroup.val h) (by decide)
    · exact absurd (congrArg BoolMeetSemigroup.val h.2) (by decide)
  · refine ⟨ReesMatrix3, inferInstance, inferInstance, ⟨0, 1, 1⟩, ⟨2, 0, 0⟩, ?_, ?_, ?_⟩
    · change (⟨0, 1 + reesSandwich 1 0 + 1, 1⟩ : ReesMatrix3) = ⟨0, 1, 1⟩
      have h10 : reesSandwich 1 0 = 2 := rfl
      rw [h10]; simp only [ReesMatrix3.mk.injEq, and_true, true_and]; decide
    · change (⟨2, 0 + reesSandwich 0 2 + 0, 0⟩ : ReesMatrix3) = ⟨2, 0, 0⟩
      have h02 : reesSandwich 0 2 = 0 := rfl
      rw [h02]; simp only [add_zero]
    · intro h
      have hval := congrArg ReesMatrix3.val h
      change (1 + reesSandwich 1 2 + 0) + reesSandwich 0 0 + (1 + reesSandwich 1 2 + 0) =
          1 + reesSandwich 1 2 + 0 at hval
      have h12 : reesSandwich 1 2 = 1 := rfl
      have h00 : reesSandwich 0 0 = 0 := rfl
      rw [h12, h00] at hval
      revert hval; decide

end Witnesses

end RegularStarSemigroup
