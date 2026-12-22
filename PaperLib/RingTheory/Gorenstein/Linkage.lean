module

public import PaperLib.RingTheory.Artinian.GorensteinSocle

import PaperLib.RingTheory.Gorenstein.ColonDuality
import PaperLib.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Length

/-!
# Peskine–Szpiro Algebraic Linkage and Golod–Schenzel Length Additivity

Building on `PaperLib.RingTheory.Gorenstein.ColonDuality` (`IsLocalRing.IsGorensteinArtin`,
`Ideal.length_map_mk_add_length_quotient`, `Ideal.map_mk_colon_eq_bot_colon_map`,
`Module.length_eq_of_surjective`, `IsLocalRing.IsGorensteinArtin.length_bot_colon_add_length`, and
`IsLocalRing.IsGorensteinArtin.bot_colon_bot_colon_eq_self`), this module develops Peskine–Szpiro
algebraic linkage of ideals modulo a base ideal `G` (`Ideal.IsLinkedMod`), unmixed colon invariance
under quotient-regular elements and quotient-annihilator correspondence, the Peskine–Szpiro
double-colon theorem and Golod–Schenzel quotient length additivity across linkage over Artinian
Gorenstein quotients `R ⧸ G`, and Schenzel's criterion for linkage to a principal extension
`G ⊔ Ideal.span {F}` together with nontrivial positive and negative linkage witnesses.

## Main declarations

- `Ideal.IsLinkedMod`, `Ideal.isLinkedMod_iff`, `RingEquiv.isLinkedMod_map_iff`:
  Peskine–Szpiro linkage modulo `G`, projections, symmetry, uniqueness, and ring-equivalence
  invariance.
- `Ideal.colon_inf_eq_colon_of_regular`, `Ideal.colon_inf_eq_colon_of_isSMulRegular`,
  `Ideal.comap_mk_bot_colon_map_eq_colon`, `Ideal.isLinkedMod_iff_isLinkedMod_bot_map`:
  unmixed colon invariance and quotient-annihilator correspondence.
- `Ideal.colon_colon_eq_self_of_isGorensteinArtin`,
  `Ideal.isLinkedMod_colon_of_isGorensteinArtin`,
  `Ideal.isLinkedMod_inf_colon_of_isGorensteinArtin`,
  `Ideal.IsLinkedMod.length_quotient_add_length_quotient`,
  `Ideal.IsLinkedMod.toNat_length_quotient_add_eq`: Peskine–Szpiro double-colon theorem and
  Golod–Schenzel quotient length additivity.
- `Ideal.isLinkedMod_sup_span_tfae`,
  `IsLocalRing.IsGorensteinArtin.quotient_iff_exists_isLinkedMod_sup_span`,
  `DualNumber.isLinkedMod_bot_maximalIdeal`, `Ideal.isLinkedMod_bot_top`,
  `Ideal.not_isLinkedMod_bot_bot`: Schenzel's principal-extension linkage criterion, Gorenstein
  quotient characterization, and nontrivial witnesses.
-/

@[expose] public section

section PeskineSzpiroLinkageDefs

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Two ideals `J, K` of a commutative semiring `R` are **algebraically linked modulo `G`** if
`G ≤ J`, `G ≤ K`, `K = G.colon J`, and `J = G.colon K`. -/
def Ideal.IsLinkedMod (G J K : Ideal R) : Prop :=
  G ≤ J ∧ G ≤ K ∧ K = G.colon J ∧ J = G.colon K

/-- Logical characterization of `Ideal.IsLinkedMod`. -/
@[grind =]
theorem Ideal.isLinkedMod_iff {G J K : Ideal R} :
    G.IsLinkedMod J K ↔ G ≤ J ∧ G ≤ K ∧ K = G.colon J ∧ J = G.colon K := Iff.rfl

/-- Left containment `G ≤ J` for ideals linked modulo `G`. -/
theorem Ideal.IsLinkedMod.le_left {G J K : Ideal R} (h : G.IsLinkedMod J K) : G ≤ J := h.1

/-- Right containment `G ≤ K` for ideals linked modulo `G`. -/
theorem Ideal.IsLinkedMod.le_right {G J K : Ideal R} (h : G.IsLinkedMod J K) : G ≤ K := h.2.1

/-- Left colon recovery `K = G.colon J` for ideals linked modulo `G`. -/
theorem Ideal.IsLinkedMod.eq_colon_left {G J K : Ideal R} (h : G.IsLinkedMod J K) : K = G.colon J :=
  h.2.2.1

/-- Right colon recovery `J = G.colon K` for ideals linked modulo `G`. -/
theorem Ideal.IsLinkedMod.eq_colon_right {G J K : Ideal R} (h : G.IsLinkedMod J K) :
    J = G.colon K := h.2.2.2

/-- Symmetry of algebraic linkage modulo `G`. -/
@[symm]
theorem Ideal.IsLinkedMod.symm {G J K : Ideal R} (h : G.IsLinkedMod J K) : G.IsLinkedMod K J :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

/-- Commutativity equivalence `G.IsLinkedMod J K ↔ G.IsLinkedMod K J`. -/
theorem Ideal.isLinkedMod_comm {G J K : Ideal R} : G.IsLinkedMod J K ↔ G.IsLinkedMod K J :=
  ⟨Ideal.IsLinkedMod.symm, Ideal.IsLinkedMod.symm⟩

/-- Right partner uniqueness: if `J` is linked modulo `G` to both `K₁` and `K₂`, then `K₁ = K₂`. -/
theorem Ideal.IsLinkedMod.right_unique {G J K₁ K₂ : Ideal R}
    (h₁ : G.IsLinkedMod J K₁) (h₂ : G.IsLinkedMod J K₂) : K₁ = K₂ :=
  h₁.eq_colon_left.trans h₂.eq_colon_left.symm

/-- Left partner uniqueness: if `J₁` and `J₂` are both linked modulo `G` to `K`, then `J₁ = J₂`. -/
theorem Ideal.IsLinkedMod.left_unique {G J₁ J₂ K : Ideal R}
    (h₁ : G.IsLinkedMod J₁ K) (h₂ : G.IsLinkedMod J₂ K) : J₁ = J₂ :=
  h₁.eq_colon_right.trans h₂.eq_colon_right.symm

/-- Any ideal `J` participating in `G.IsLinkedMod J K` equals `G.colon (G.colon J)`. -/
theorem Ideal.IsLinkedMod.colon_colon_left {G J K : Ideal R} (h : G.IsLinkedMod J K) :
    G.colon (G.colon J) = J := by rw [← h.eq_colon_left, ← h.eq_colon_right]

/-- Any ideal `K` participating in `G.IsLinkedMod J K` equals `G.colon (G.colon K)`. -/
theorem Ideal.IsLinkedMod.colon_colon_right {G J K : Ideal R} (h : G.IsLinkedMod J K) :
    G.colon (G.colon K) = K := h.symm.colon_colon_left

/-- Ring equivalences transport algebraic linkage of ideals. -/
theorem Ideal.IsLinkedMod.map {G J K : Ideal R} (h : G.IsLinkedMod J K) (e : R ≃+* S) :
    (Ideal.map (e : R →+* S) G).IsLinkedMod (Ideal.map (e : R →+* S) J)
      (Ideal.map (e : R →+* S) K) :=
  ⟨Ideal.map_mono h.le_left, Ideal.map_mono h.le_right,
    by rw [h.eq_colon_left]; exact Ideal.map_ringEquiv_colon_set e G J,
    by rw [h.eq_colon_right]; exact Ideal.map_ringEquiv_colon_set e G K⟩

/-- Algebraic linkage is invariant under mapping ideals along a ring equivalence. -/
theorem RingEquiv.isLinkedMod_map_iff (e : R ≃+* S) {G J K : Ideal R} :
    (Ideal.map (e : R →+* S) G).IsLinkedMod (Ideal.map (e : R →+* S) J)
        (Ideal.map (e : R →+* S) K) ↔ G.IsLinkedMod J K := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map e⟩
  have h' := h.map e.symm
  have hmap : ∀ I : Ideal R,
      Ideal.map (e.symm : S →+* R) (Ideal.map (e : R →+* S) I) = I := fun I ↦ by
    rw [Ideal.map_map, show ((e.symm : S →+* R).comp (e : R →+* S)) = RingHom.id R by
      ext x; simp, Ideal.map_id]
  rwa [hmap G, hmap J, hmap K] at h'

end PeskineSzpiroLinkageDefs

section UnmixedColonAndQuotientCorrespondence

/-- **Unmixed Colon Invariance**: over a commutative semiring `R`, if `I` contains an element `c`
that is `G`-regular (`∀ z : R, c * z ∈ G → z ∈ G`), then `G.colon (J ⊓ I) = G.colon J`. -/
theorem Ideal.colon_inf_eq_colon_of_regular {R : Type*} [CommSemiring R] {G J I : Ideal R} {c : R}
    (hcI : c ∈ I) (hreg : ∀ z : R, c * z ∈ G → z ∈ G) :
    G.colon (J ⊓ I) = G.colon J := by
  refine le_antisymm (fun x hx ↦ Submodule.mem_colon.mpr fun y hy ↦ ?_)
    (Submodule.colon_mono le_rfl Set.inter_subset_left)
  have hcy : y * c ∈ (J ⊓ I : Set R) :=
    ⟨Ideal.mul_mem_right c J hy, Ideal.mul_mem_left I y hcI⟩
  have hxcy : x * (y * c) ∈ G := Submodule.mem_colon.mp hx (y * c) hcy
  have hcx : c * (x * y) ∈ G := (show c * (x * y) = x * (y * c) by ring) ▸ hxcy
  exact hreg (x * y) hcx

variable {R : Type*} [CommRing R]

/-- Scalar regularity `IsSMulRegular (R ⧸ G) c` on the quotient module `R ⧸ G` holds if and only if
`c * z ∈ G → z ∈ G` for all `z : R`. -/
theorem Ideal.isSMulRegular_quotient_iff {G : Ideal R} {c : R} :
    IsSMulRegular (R ⧸ G) c ↔ ∀ z : R, c * z ∈ G → z ∈ G := by
  refine ⟨fun h z hcz ↦ ?_, fun h x y hxy ↦ ?_⟩
  · have h0 : (c • Ideal.Quotient.mk G z : R ⧸ G) = c • (0 : R ⧸ G) :=
      (Ideal.Quotient.eq_zero_iff_mem.mpr hcz).trans (smul_zero c).symm
    exact Ideal.Quotient.eq_zero_iff_mem.mp (h h0)
  · obtain ⟨rx, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨ry, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq.mpr (h (rx - ry) (mul_sub c rx ry ▸ Ideal.Quotient.eq.mp hxy))

/-- **Unmixed Colon Invariance via `IsSMulRegular`**: if `c ∈ I` acts regularly on `R ⧸ G`, then
`G.colon (J ⊓ I) = G.colon J`. -/
theorem Ideal.colon_inf_eq_colon_of_isSMulRegular {G J I : Ideal R} {c : R} (hcI : c ∈ I)
    (hreg : IsSMulRegular (R ⧸ G) c) : G.colon (J ⊓ I) = G.colon J :=
  Ideal.colon_inf_eq_colon_of_regular hcI (Ideal.isSMulRegular_quotient_iff.mp hreg)

/-- For any ideals `G, J` of `R`, the preimage in `R` of
`(⊥ : Ideal (R ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J)` is `G.colon J`. -/
theorem Ideal.comap_mk_bot_colon_map_eq_colon (G J : Ideal R) :
    Ideal.comap (Ideal.Quotient.mk G)
        ((⊥ : Ideal (R ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J)) = G.colon J := by
  ext r; rw [Ideal.mem_comap, Submodule.mem_colon, Submodule.mem_colon]
  refine ⟨fun h j hj ↦ ?_, fun h a ha ↦ ?_⟩
  · simp only [smul_eq_mul]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← smul_eq_mul, ← Submodule.mem_bot (R := R ⧸ G)]
    exact h (Ideal.Quotient.mk G j) (Ideal.mem_map_of_mem _ hj)
  · obtain ⟨j, hjJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
    simp only [Submodule.mem_bot, smul_eq_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact h j hjJ

/-- Ideal correspondence saturation: if `G ≤ J`, the preimage in `R` of the image of `J` in `R ⧸ G`
equals `J`. -/
theorem Ideal.comap_map_mk_of_le {G J : Ideal R} (hGJ : G ≤ J) :
    Ideal.comap (Ideal.Quotient.mk G) (Ideal.map (Ideal.Quotient.mk G) J) = J := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_eq_left.mpr hGJ]

/-- **Quotient Reduction of Algebraic Linkage**: ideals `J, K` of `R` are linked modulo `G` if and
only if `G ≤ J`, `G ≤ K`, and their images in `R ⧸ G` are linked modulo `⊥`. -/
theorem Ideal.isLinkedMod_iff_isLinkedMod_bot_map {G J K : Ideal R} :
    G.IsLinkedMod J K ↔ G ≤ J ∧ G ≤ K ∧
      (⊥ : Ideal (R ⧸ G)).IsLinkedMod (Ideal.map (Ideal.Quotient.mk G) J)
        (Ideal.map (Ideal.Quotient.mk G) K) := by
  rw [Ideal.isLinkedMod_iff, Ideal.isLinkedMod_iff]
  refine ⟨fun ⟨hGJ, hGK, hK, hJ⟩ ↦ ⟨hGJ, hGK, bot_le, bot_le, ?_, ?_⟩,
    fun ⟨hGJ, hGK, _, _, hK', hJ'⟩ ↦ ⟨hGJ, hGK, ?_, ?_⟩⟩
  · rw [hK, Ideal.map_mk_colon_eq_bot_colon_map]
  · rw [hJ, Ideal.map_mk_colon_eq_bot_colon_map]
  · have hc := congrArg (Ideal.comap (Ideal.Quotient.mk G)) hK'
    rwa [Ideal.comap_map_mk_of_le hGK, Ideal.comap_mk_bot_colon_map_eq_colon] at hc
  · have hc := congrArg (Ideal.comap (Ideal.Quotient.mk G)) hJ'
    rwa [Ideal.comap_map_mk_of_le hGJ, Ideal.comap_mk_bot_colon_map_eq_colon] at hc

end UnmixedColonAndQuotientCorrespondence

section PeskineSzpiroAndGolodSchenzel

variable {R : Type*} [CommRing R]

private lemma map_mk_inf_of_le {G J₁ J₂ : Ideal R} (h₁ : G ≤ J₁) (h₂ : G ≤ J₂) :
    Ideal.map (Ideal.Quotient.mk G) (J₁ ⊓ J₂ : Ideal R) =
      Ideal.map (Ideal.Quotient.mk G) J₁ ⊓ Ideal.map (Ideal.Quotient.mk G) J₂ := by
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)) ?_
  intro q hq; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.mem_map_of_mem _
    ⟨(Ideal.comap_map_mk_of_le h₁).symm ▸ hq.1, (Ideal.comap_map_mk_of_le h₂).symm ▸ hq.2⟩

private lemma map_mk_covBy_iff_of_le {G A B : Ideal R} (hGA : G ≤ A) (hGB : G ≤ B) :
    Ideal.map (Ideal.Quotient.mk G) A ⋖ Ideal.map (Ideal.Quotient.mk G) B ↔ A ⋖ B := by
  have hlt_iff : ∀ {X Y : Ideal R}, G ≤ X → G ≤ Y →
      (Ideal.map (Ideal.Quotient.mk G) X < Ideal.map (Ideal.Quotient.mk G) Y ↔ X < Y) := by
    intro X Y hGX hGY
    have hle_iff : ∀ {U V : Ideal R}, G ≤ U → G ≤ V →
        (Ideal.map (Ideal.Quotient.mk G) U ≤ Ideal.map (Ideal.Quotient.mk G) V ↔ U ≤ V) :=
      fun hGU hGV ↦ ⟨fun h ↦ by
        rw [← Ideal.comap_map_mk_of_le hGU, ← Ideal.comap_map_mk_of_le hGV]
        exact Ideal.comap_mono h, Ideal.map_mono⟩
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle_iff hGX hGY, hle_iff hGY hGX]
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨(hlt_iff hGA hGB).mp hlt, fun L hAL hLB ↦
      hcov ((hlt_iff hGA (hGA.trans hAL.le)).mpr hAL) ((hlt_iff (hGA.trans hAL.le) hGB).mpr hLB)⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨(hlt_iff hGA hGB).mpr hlt, fun L' hAL' hL'B ↦ ?_⟩⟩
  set L : Ideal R := Ideal.comap (Ideal.Quotient.mk G) L'
  have hGL : G ≤ L := by
    rw [← Ideal.mk_ker (I := G), RingHom.ker_eq_comap_bot]
    exact Ideal.comap_mono bot_le
  have hmapL : Ideal.map (Ideal.Quotient.mk G) L = L' :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective L'
  exact hcov ((hlt_iff hGA hGL).mp (hmapL.symm ▸ hAL')) ((hlt_iff hGL hGB).mp (hmapL.symm ▸ hL'B))

/-- **Peskine–Szpiro Double-Colon Identity**: when `R ⧸ G` is an Artinian Gorenstein local ring,
every ideal `J` of `R` with `G ≤ J` satisfies `G.colon (G.colon J) = J`. -/
theorem Ideal.colon_colon_eq_self_of_isGorensteinArtin {G J : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    G.colon (G.colon J) = J := by
  rw [← Ideal.comap_mk_bot_colon_map_eq_colon G (G.colon J),
    Ideal.map_mk_colon_eq_bot_colon_map G J, hG.bot_colon_bot_colon_eq_self,
    Ideal.comap_map_mk_of_le hGJ]

/-- **Peskine–Szpiro Linkage Duality**: when `R ⧸ G` is an Artinian Gorenstein local ring and
`G ≤ J`, the ideals `J` and `G.colon J` are algebraically linked modulo `G`. -/
theorem Ideal.isLinkedMod_colon_of_isGorensteinArtin {G J : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    G.IsLinkedMod J (G.colon J) :=
  ⟨hGJ, Ideal.le_colon, rfl, (Ideal.colon_colon_eq_self_of_isGorensteinArtin hG hGJ).symm⟩

/-- Symmetric form of Peskine–Szpiro linkage duality: when `R ⧸ G` is an Artinian Gorenstein local
ring and `G ≤ J`, `G.colon J` and `J` are algebraically linked modulo `G`. -/
theorem Ideal.isLinkedMod_colon_left_of_isGorensteinArtin {G J : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) : G.IsLinkedMod (G.colon J) J :=
  (Ideal.isLinkedMod_colon_of_isGorensteinArtin hG hGJ).symm

/-- Over an Artinian Gorenstein local quotient `R ⧸ G`, for any `J` with `G ≤ J`, an ideal `K` is
linked to `J` modulo `G` if and only if `K = G.colon J`. -/
theorem Ideal.isLinkedMod_iff_eq_colon_of_isGorensteinArtin {G J K : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    G.IsLinkedMod J K ↔ K = G.colon J :=
  ⟨Ideal.IsLinkedMod.eq_colon_left,
    fun hK ↦ hK ▸ Ideal.isLinkedMod_colon_of_isGorensteinArtin hG hGJ⟩

/-- **Relative Intersection–Sum Colon Duality**: when `R ⧸ G` is an Artinian Gorenstein local ring
and `G ≤ J₁`, `G ≤ J₂`, one has `G.colon (J₁ ⊓ J₂) = G.colon J₁ ⊔ G.colon J₂`. -/
theorem Ideal.colon_inf_eq_sup_colon_of_isGorensteinArtin {G J₁ J₂ : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (h₁ : G ≤ J₁) (h₂ : G ≤ J₂) :
    G.colon (J₁ ⊓ J₂) = G.colon J₁ ⊔ G.colon J₂ := by
  rw [← Submodule.coe_inf, ← Ideal.comap_mk_bot_colon_map_eq_colon G (J₁ ⊓ J₂),
    map_mk_inf_of_le h₁ h₂, hG.bot_colon_inf_eq_sup_bot_colon,
    ← Ideal.map_mk_colon_eq_bot_colon_map, ← Ideal.map_mk_colon_eq_bot_colon_map,
    ← Ideal.map_sup, Ideal.comap_map_mk_of_le (Ideal.le_colon.trans le_sup_left)]

/-- **Peskine–Szpiro–Schenzel Unmixed Linkage Duality**: when `R ⧸ G` is an Artinian Gorenstein
local ring, `G ≤ J`, and `I` contains a `G`-regular element `c`, the ideal `J` is linked modulo `G`
to `G.colon (J ⊓ I)`. -/
theorem Ideal.isLinkedMod_inf_colon_of_isGorensteinArtin {G J I : Ideal R} {c : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J)
    (hcI : c ∈ I) (hreg : ∀ z : R, c * z ∈ G → z ∈ G) : G.IsLinkedMod J (G.colon (J ⊓ I)) :=
  Ideal.colon_inf_eq_colon_of_regular (J := J) hcI hreg ▸
    Ideal.isLinkedMod_colon_of_isGorensteinArtin hG hGJ

/-- `IsSMulRegular` form of unmixed linkage duality: if `R ⧸ G` is an Artinian Gorenstein local
ring, `G ≤ J`, and `c ∈ I` acts regularly on `R ⧸ G`, then `J` and `G.colon (J ⊓ I)` are linked
modulo `G`. -/
theorem Ideal.isLinkedMod_inf_colon_of_isSMulRegular {G J I : Ideal R} {c : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)] (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G))
    (hGJ : G ≤ J) (hcI : c ∈ I) (hreg : IsSMulRegular (R ⧸ G) c) :
    G.IsLinkedMod J (G.colon (J ⊓ I)) :=
  Ideal.isLinkedMod_inf_colon_of_isGorensteinArtin hG hGJ hcI
    (Ideal.isSMulRegular_quotient_iff.mp hreg)

/-- Over an Artinian Gorenstein local quotient `R ⧸ G`, algebraic linkage reverses ideal covering
relations: if `G.IsLinkedMod J₁ K₁` and `G.IsLinkedMod J₂ K₂`, then `J₁ ⋖ J₂ ↔ K₂ ⋖ K₁`. -/
theorem Ideal.IsLinkedMod.covBy_iff {G J₁ K₁ J₂ K₂ : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G))
    (h₁ : G.IsLinkedMod J₁ K₁) (h₂ : G.IsLinkedMod J₂ K₂) :
    J₁ ⋖ J₂ ↔ K₂ ⋖ K₁ := by
  rw [← map_mk_covBy_iff_of_le h₁.le_left h₂.le_left,
    ← map_mk_covBy_iff_of_le h₂.le_right h₁.le_right,
    h₁.eq_colon_left, h₂.eq_colon_left, Ideal.map_mk_colon_eq_bot_colon_map,
    Ideal.map_mk_colon_eq_bot_colon_map]
  exact hG.covBy_bot_colon_iff.symm

/-- **Golod–Schenzel Quotient Length Additivity Across Linkage**: when `R ⧸ G` is an Artinian
Gorenstein local ring and `J, K` are linked modulo `G`,
`Module.length R (R ⧸ J) + Module.length R (R ⧸ K) = Module.length R (R ⧸ G)`. -/
theorem Ideal.IsLinkedMod.length_quotient_add_length_quotient {G J K : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (h : G.IsLinkedMod J K) :
    Module.length R (R ⧸ J) + Module.length R (R ⧸ K) = Module.length R (R ⧸ G) := by
  have hGJ := Ideal.length_map_mk_add_length_quotient h.le_left
  have hGK := Ideal.length_map_mk_add_length_quotient h.le_right
  have hsoc := hG.length_bot_colon_add_length (Ideal.map (Ideal.Quotient.mk G) J)
  rw [← Ideal.map_mk_colon_eq_bot_colon_map, ← h.eq_colon_left] at hsoc
  have hlenK : Module.length R (Ideal.map (Ideal.Quotient.mk G) K) =
      Module.length (R ⧸ G) (Ideal.map (Ideal.Quotient.mk G) K) :=
    Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
  have hlenJ : Module.length R (Ideal.map (Ideal.Quotient.mk G) J) =
      Module.length (R ⧸ G) (Ideal.map (Ideal.Quotient.mk G) J) :=
    Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
  have hlenG : Module.length R (R ⧸ G) = Module.length (R ⧸ G) (R ⧸ G) :=
    Module.length_eq_of_surjective Ideal.Quotient.mk_surjective
  have htop : Module.length R (Ideal.map (Ideal.Quotient.mk G) J) ≠ ⊤ :=
    hlenJ ▸ Module.length_ne_top
  have hK_eq_quotJ : Module.length R (Ideal.map (Ideal.Quotient.mk G) K) =
      Module.length R (R ⧸ J) := by
    have hsum1 : Module.length R (Ideal.map (Ideal.Quotient.mk G) K) +
        Module.length R (Ideal.map (Ideal.Quotient.mk G) J) = Module.length R (R ⧸ G) := by
      rw [hlenK, hlenJ, hlenG]; exact hsoc
    exact WithTop.add_right_cancel htop (hsum1.trans (by rw [add_comm] at hGJ; exact hGJ.symm))
  rwa [← hK_eq_quotJ]

/-- Commuted form of Golod–Schenzel quotient length additivity across linkage:
`Module.length R (R ⧸ K) + Module.length R (R ⧸ J) = Module.length R (R ⧸ G)`. -/
theorem Ideal.IsLinkedMod.add_length_quotient_eq {G J K : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (h : G.IsLinkedMod J K) :
    Module.length R (R ⧸ K) + Module.length R (R ⧸ J) = Module.length R (R ⧸ G) :=
  h.symm.length_quotient_add_length_quotient hG

/-- When `R ⧸ G` is an Artinian ring and `G ≤ J`, the quotient `R ⧸ J` has finite `R`-module length
`Module.length R (R ⧸ J) ≠ ⊤`. -/
theorem Ideal.length_quotient_ne_top_of_le {G J : Ideal R} [IsArtinianRing (R ⧸ G)]
    (hGJ : G ≤ J) : Module.length R (R ⧸ J) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (TauCeti.length_quotient_anti hGJ)
  rw [Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := G))]
  exact Module.length_ne_top

/-- Natural-number form of Golod–Schenzel quotient length additivity across linkage: when `R ⧸ G`
is an Artinian Gorenstein local ring and `J, K` are linked modulo `G`,
`(Module.length R (R ⧸ J)).toNat + (Module.length R (R ⧸ K)).toNat =
(Module.length R (R ⧸ G)).toNat`. -/
theorem Ideal.IsLinkedMod.toNat_length_quotient_add_eq {G J K : Ideal R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (h : G.IsLinkedMod J K) :
    (Module.length R (R ⧸ J)).toNat + (Module.length R (R ⧸ K)).toNat =
      (Module.length R (R ⧸ G)).toNat := by
  rw [← ENat.toNat_add (Ideal.length_quotient_ne_top_of_le h.le_left)
    (Ideal.length_quotient_ne_top_of_le h.le_right),
    h.length_quotient_add_length_quotient hG]

end PeskineSzpiroAndGolodSchenzel

section SchenzelPrincipalLinkage

section CommRing

variable {R : Type*} [CommRing R]

/-- For any ideal `G` of `R` and element `F : R`, the image of `G ⊔ Ideal.span {F}` in `R ⧸ G` is
the principal ideal `Ideal.span {Ideal.Quotient.mk G F}`. -/
theorem Ideal.map_mk_sup_span_eq_span_singleton (G : Ideal R) (F : R) :
    Ideal.map (Ideal.Quotient.mk G) (G ⊔ Ideal.span {F}) = Ideal.span {Ideal.Quotient.mk G F} := by
  rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span, Set.image_singleton]

/-- For `G ≤ J` in `R` and `F : R`, one has `J = G ⊔ Ideal.span {F}` if and only if the image of `J`
in `R ⧸ G` equals `Ideal.span {Ideal.Quotient.mk G F}`. -/
theorem Ideal.eq_sup_span_iff_map_mk_eq_span {G J : Ideal R} (hGJ : G ≤ J) (F : R) :
    J = G ⊔ Ideal.span {F} ↔
      Ideal.map (Ideal.Quotient.mk G) J = Ideal.span {Ideal.Quotient.mk G F} := by
  refine ⟨fun hJ ↦ hJ ▸ Ideal.map_mk_sup_span_eq_span_singleton G F, fun hmap ↦ ?_⟩
  have h1 := congrArg (Ideal.comap (Ideal.Quotient.mk G)) hmap
  rwa [← Ideal.map_mk_sup_span_eq_span_singleton G F, Ideal.comap_map_mk_of_le hGJ,
    Ideal.comap_map_mk_of_le le_sup_left] at h1

/-- **Schenzel's Principal-Extension Linkage Criterion (Sufficiency)**: when `R ⧸ G` is an Artinian
Gorenstein local ring, `G ≤ J`, and `G.colon J = G ⊔ Ideal.span {F}`, the ideals `J` and
`G ⊔ Ideal.span {F}` are linked modulo `G`. -/
theorem Ideal.isLinkedMod_sup_span_of_colon_eq {G J : Ideal R} {F : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)] (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G))
    (hGJ : G ≤ J) (hcol : G.colon J = G ⊔ Ideal.span {F}) : G.IsLinkedMod J (G ⊔ Ideal.span {F}) :=
  hcol ▸ Ideal.isLinkedMod_colon_of_isGorensteinArtin hG hGJ

/-- **Schenzel's Principal-Extension Linkage Criterion**: when `R ⧸ G` is an Artinian Gorenstein
local ring and `G ≤ J`, `J` is linked modulo `G` to `G ⊔ Ideal.span {F}` if and only if
`G.colon J = G ⊔ Ideal.span {F}`. -/
theorem Ideal.isLinkedMod_sup_span_iff_colon_eq {G J : Ideal R} {F : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    G.IsLinkedMod J (G ⊔ Ideal.span {F}) ↔ G.colon J = G ⊔ Ideal.span {F} :=
  ⟨fun hlink ↦ hlink.eq_colon_left.symm, Ideal.isLinkedMod_sup_span_of_colon_eq hG hGJ⟩

/-- **Schenzel's Quotient-Image Colon Criterion**: when `R ⧸ G` is an Artinian Gorenstein local ring
and `G ≤ J`, `J` is linked modulo `G` to `G ⊔ Ideal.span {F}` if and only if the image of
`G.colon J` in `R ⧸ G` is generated by `Ideal.Quotient.mk G F`. -/
theorem Ideal.isLinkedMod_sup_span_iff_map_mk_colon_eq {G J : Ideal R} {F : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    G.IsLinkedMod J (G ⊔ Ideal.span {F}) ↔
      Ideal.map (Ideal.Quotient.mk G) (G.colon J) = Ideal.span {Ideal.Quotient.mk G F} :=
  (Ideal.isLinkedMod_sup_span_iff_colon_eq hG hGJ).trans
    (Ideal.eq_sup_span_iff_map_mk_eq_span Ideal.le_colon F)

/-- **Schenzel's Quotient-Annihilator Linkage Criterion**: when `R ⧸ G` is an Artinian Gorenstein
local ring and `G ≤ J`, `J` is linked modulo `G` to `G ⊔ Ideal.span {F}` if and only if in `R ⧸ G`
the annihilator `(⊥ : Ideal (R ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J)` equals
`Ideal.span {Ideal.Quotient.mk G F}`. -/
theorem Ideal.isLinkedMod_sup_span_iff_bot_colon_map_mk_eq {G J : Ideal R} {F : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    G.IsLinkedMod J (G ⊔ Ideal.span {F}) ↔
      (⊥ : Ideal (R ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J) =
        Ideal.span {Ideal.Quotient.mk G F} := by
  rw [Ideal.isLinkedMod_sup_span_iff_map_mk_colon_eq hG hGJ, Ideal.map_mk_colon_eq_bot_colon_map]

/-- **Schenzel's Four-Way Principal-Extension Linkage Equivalence**: when `R ⧸ G` is an Artinian
Gorenstein local ring, `G ≤ J`, and `F : R`, linkage of `J` to `G ⊔ Ideal.span {F}` modulo `G`, the
colon identity `G.colon J = G ⊔ Ideal.span {F}`, the quotient colon image identity
`Ideal.map (Ideal.Quotient.mk G) (G.colon J) = Ideal.span {Ideal.Quotient.mk G F}`, and the
quotient annihilator identity `(⊥ : Ideal (R ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J) =
Ideal.span {Ideal.Quotient.mk G F}` are equivalent. -/
theorem Ideal.isLinkedMod_sup_span_tfae {G J : Ideal R} {F : R}
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) (hGJ : G ≤ J) :
    List.TFAE
      [G.IsLinkedMod J (G ⊔ Ideal.span {F}),
       G.colon J = G ⊔ Ideal.span {F},
       Ideal.map (Ideal.Quotient.mk G) (G.colon J) =
         Ideal.span {Ideal.Quotient.mk G F},
       (⊥ : Ideal (R ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J) =
         Ideal.span {Ideal.Quotient.mk G F}] := by
  tfae_have 1 ↔ 2 := Ideal.isLinkedMod_sup_span_iff_colon_eq hG hGJ
  tfae_have 1 ↔ 3 := Ideal.isLinkedMod_sup_span_iff_map_mk_colon_eq hG hGJ
  tfae_have 1 ↔ 4 := Ideal.isLinkedMod_sup_span_iff_bot_colon_map_mk_eq hG hGJ
  tfae_finish

/-- **Linkage Characterization of Gorenstein Artinian Quotients**: when `G ≤ J` in `R` and `R ⧸ G`
is an Artinian Gorenstein local ring, a local quotient `R ⧸ J` is Artinian Gorenstein if and only if
`J` is linked modulo `G` to a principal extension `G ⊔ Ideal.span {F}` with `F ∉ G`. -/
theorem IsLocalRing.IsGorensteinArtin.quotient_iff_exists_isLinkedMod_sup_span
    {G J : Ideal R} (hGJ : G ≤ J)
    [IsLocalRing (R ⧸ G)] [IsArtinianRing (R ⧸ G)] [IsLocalRing (R ⧸ J)]
    (hG : IsLocalRing.IsGorensteinArtin (R ⧸ G)) :
    IsLocalRing.IsGorensteinArtin (R ⧸ J) ↔
      ∃ F ∉ G, G.IsLinkedMod J (G ⊔ Ideal.span {F}) := by
  let J' : Ideal (R ⧸ G) := Ideal.map (Ideal.Quotient.mk G) J
  let e : (R ⧸ G) ⧸ J' ≃+* R ⧸ J := DoubleQuot.quotQuotEquivQuotOfLE hGJ
  have : Nontrivial ((R ⧸ G) ⧸ J') := e.toEquiv.nontrivial
  have : IsLocalRing ((R ⧸ G) ⧸ J') := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  rw [← e.isGorensteinArtin_iff, hG.quotient_iff_exists_bot_colon_span_singleton J']
  constructor
  · rintro ⟨u', hu'0, hJ'⟩
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective u'
    refine ⟨F, fun hFG ↦ hu'0 (Ideal.Quotient.eq_zero_iff_mem.mpr hFG), ?_⟩
    rw [Ideal.isLinkedMod_sup_span_iff_bot_colon_map_mk_eq hG hGJ]
    change (⊥ : Ideal (R ⧸ G)).colon J' = Ideal.span ({Ideal.Quotient.mk G F} : Set (R ⧸ G))
    rw [hJ', hG.bot_colon_bot_colon_eq_self]
  · rintro ⟨F, hFG, hlink⟩
    refine ⟨Ideal.Quotient.mk G F, fun h0 ↦ hFG (Ideal.Quotient.eq_zero_iff_mem.mp h0), ?_⟩
    have hcol : (⊥ : Ideal (R ⧸ G)).colon J' = Ideal.span ({Ideal.Quotient.mk G F} : Set (R ⧸ G)) :=
      (Ideal.isLinkedMod_sup_span_iff_bot_colon_map_mk_eq hG hGJ).mp hlink
    rw [← hcol, hG.bot_colon_bot_colon_eq_self]

end CommRing

section CommSemiringObstructions

variable {R : Type*} [CommSemiring R]

/-- If an ideal `Q` of `R` is linked to `G` modulo `G`, then `Q = ⊤`. -/
theorem Ideal.eq_top_of_isLinkedMod_self {G Q : Ideal R} (hlink : G.IsLinkedMod Q G) : Q = ⊤ := by
  rw [hlink.eq_colon_right, Ideal.colon_set_self]

/-- **Properness Obstruction in Principal-Extension Linkage**: if `Q ≠ ⊤` is linked modulo `G` to
`G ⊔ Ideal.span {F}`, then `F ∉ G`. -/
theorem Ideal.notMem_of_isLinkedMod_sup_span {G Q : Ideal R} {F : R}
    (hlink : G.IsLinkedMod Q (G ⊔ Ideal.span {F})) (hQ : Q ≠ ⊤) : F ∉ G := by
  intro hFG
  have hsup : G ⊔ Ideal.span {F} = G :=
    sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem F G).mpr hFG)
  rw [hsup] at hlink
  exact hQ (Ideal.eq_top_of_isLinkedMod_self hlink)

/-- Over any commutative semiring `R`, the ideals `⊥` and `⊤` are linked modulo `⊥`. -/
theorem Ideal.isLinkedMod_bot_top : (⊥ : Ideal R).IsLinkedMod ⊥ ⊤ :=
  ⟨bot_le, bot_le, (Ideal.colon_set_self ⊥).symm, (Ideal.colon_set_top ⊥).symm⟩

/-- Over any commutative semiring `R`, the ideals `⊤` and `⊥` are linked modulo `⊥`. -/
theorem Ideal.isLinkedMod_top_bot : (⊥ : Ideal R).IsLinkedMod ⊤ ⊥ := Ideal.isLinkedMod_bot_top.symm

/-- Negative nontrivial witness: over any nontrivial commutative semiring `R`, the zero ideal `⊥` is
not self-linked modulo `⊥`. -/
theorem Ideal.not_isLinkedMod_bot_bot [Nontrivial R] : ¬ (⊥ : Ideal R).IsLinkedMod ⊥ ⊥ :=
  fun h ↦ bot_ne_top (h.eq_colon_left.trans (Ideal.colon_set_self ⊥))

/-- Negative nontrivial witness: over any nontrivial commutative semiring `R`, the unit ideal `⊤` is
not self-linked modulo `⊥`. -/
theorem Ideal.not_isLinkedMod_bot_top_top [Nontrivial R] : ¬ (⊥ : Ideal R).IsLinkedMod ⊤ ⊤ :=
  fun h ↦ Ideal.not_isLinkedMod_bot_bot (h.right_unique Ideal.isLinkedMod_top_bot ▸ h)

end CommSemiringObstructions

section Witnesses

/-- Over a field `K` and a nontrivial `K`-vector space `M`, the colon annihilator of the maximal
ideal of `TrivSqZeroExt K M` equals the maximal ideal itself. -/
theorem TrivSqZeroExt.bot_colon_maximalIdeal_eq_maximalIdeal
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Nontrivial M] :
    (⊥ : Ideal (TrivSqZeroExt K M)).colon (IsLocalRing.maximalIdeal (TrivSqZeroExt K M)) =
      IsLocalRing.maximalIdeal (TrivSqZeroExt K M) := by
  rw [← Ideal.socle_self_eq_bot_colon, TrivSqZeroExt.socle_maximalIdeal_eq_maximalIdeal]

/-- Over a field `K` and a nontrivial `K`-vector space `M`, the maximal ideal of
`TrivSqZeroExt K M` is self-linked modulo `⊥`. -/
theorem TrivSqZeroExt.isLinkedMod_bot_maximalIdeal
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module Kᵐᵒᵖ M] [IsCentralScalar K M]
    [Nontrivial M] :
    (⊥ : Ideal (TrivSqZeroExt K M)).IsLinkedMod
      (IsLocalRing.maximalIdeal (TrivSqZeroExt K M))
      (IsLocalRing.maximalIdeal (TrivSqZeroExt K M)) := by
  have hcol := TrivSqZeroExt.bot_colon_maximalIdeal_eq_maximalIdeal (K := K) (M := M)
  exact ⟨bot_le, bot_le, hcol.symm, hcol.symm⟩

/-- Positive nontrivial witness over the Artinian Gorenstein dual-number ring `DualNumber K`: its
maximal ideal `IsLocalRing.maximalIdeal (DualNumber K)` is self-linked modulo `⊥`. -/
theorem DualNumber.isLinkedMod_bot_maximalIdeal (K : Type*) [Field K] :
    (⊥ : Ideal (DualNumber K)).IsLinkedMod (IsLocalRing.maximalIdeal (DualNumber K))
      (IsLocalRing.maximalIdeal (DualNumber K)) := TrivSqZeroExt.isLinkedMod_bot_maximalIdeal

/-- Sharpness witness for Golod–Schenzel length additivity: over the non-Gorenstein Artinian local
ring `D = TrivSqZeroExt K (K × K)`, the maximal ideal `𝔪_D` is self-linked modulo `⊥`, yet
`Module.length D (D ⧸ 𝔪_D) + Module.length D (D ⧸ 𝔪_D) ≠ Module.length D (D ⧸ ⊥)`. -/
theorem TrivSqZeroExt.length_quotient_maximalIdeal_add_ne_prod_self (K : Type*) [Field K] :
    (⊥ : Ideal (TrivSqZeroExt K (K × K))).IsLinkedMod
        (IsLocalRing.maximalIdeal (TrivSqZeroExt K (K × K)))
        (IsLocalRing.maximalIdeal (TrivSqZeroExt K (K × K))) ∧
      Module.length (TrivSqZeroExt K (K × K))
          (TrivSqZeroExt K (K × K) ⧸ IsLocalRing.maximalIdeal (TrivSqZeroExt K (K × K))) +
        Module.length (TrivSqZeroExt K (K × K))
          (TrivSqZeroExt K (K × K) ⧸ IsLocalRing.maximalIdeal (TrivSqZeroExt K (K × K))) ≠
        Module.length (TrivSqZeroExt K (K × K))
          (TrivSqZeroExt K (K × K) ⧸ (⊥ : Ideal (TrivSqZeroExt K (K × K)))) := by
  set D := TrivSqZeroExt K (K × K)
  refine ⟨TrivSqZeroExt.isLinkedMod_bot_maximalIdeal, ?_⟩
  have hm : Module.length D (D ⧸ IsLocalRing.maximalIdeal D) = 1 :=
    Ideal.isMaximal_iff_length_quotient_eq_one.mp (IsLocalRing.maximalIdeal.isMaximal D)
  have hbot : Module.length D (D ⧸ (⊥ : Ideal D)) = 3 :=
    ((Submodule.quotEquivOfEqBot (⊥ : Ideal D) rfl).length_eq).trans
      (TrivSqZeroExt.length_prod_self_eq_three K)
  rw [hm, hbot]; decide

/-- Mixed-characteristic positive witness: in the Gorenstein Artinian local ring `ZMod 4`, the
proper nonzero ideal `Ideal.span {(2 : ZMod 4)}` is self-linked modulo `⊥`. -/
theorem ZMod.isLinkedMod_bot_span_two_zmod4 :
    (⊥ : Ideal (ZMod 4)).IsLinkedMod (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)))
      (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) := by
  have hcol : (⊥ : Ideal (ZMod 4)).colon (Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4))) =
      Ideal.span ({(2 : ZMod 4)} : Set (ZMod 4)) := by
    ext x; rw [Ideal.mem_colon_span_singleton, Submodule.mem_bot, Submodule.mem_span_singleton]
    refine ⟨fun h ↦ ?_, fun ⟨a, ha⟩ ↦ by subst ha; fin_cases a <;> decide⟩
    fin_cases x <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact absurd h (by decide)
  exact ⟨bot_le, bot_le, hcol.symm, hcol.symm⟩

end Witnesses

end SchenzelPrincipalLinkage
