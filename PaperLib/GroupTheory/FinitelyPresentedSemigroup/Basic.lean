module

public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Separability.Basic

/-!
# Semigroup Presentations, Elementary Rewriting, and Finite Presentability

Foundational theory of positive semigroup presentations, Thue elementary rewriting sequences,
universal factorizations, finite presentability (`Semigroup.IsFinitelyPresented`), Tietze finite
generator invariance, retract inheritance, and restriction of presentations to complements of
two-sided ideals.

## Main declarations

- `SemigroupPresentation.SymmMem`, `SemigroupPresentation.IsElementaryStep`,
  `SemigroupPresentation.isElementaryStep_iff_cases`,
  `SemigroupPresentation.con_iff_reflTransGen_isElementaryStep`,
  `SemigroupPresentation.con_iff_exists_elementarySeq`,
  `SemigroupPresentation.con_iff_exists_finite_subset`, `SemigroupPresentation.mapRels`,
  `PresentedSemigroup.congrEquiv`: symmetric relation membership, single-step and multi-step Thue
  rewriting on `FreeSemigroup A`, finite-subset compactness, and alphabet-bijection transport.
- `Semigroup.IsDefinedByPresentation`, `Semigroup.isDefinedByPresentation_of`,
  `Semigroup.IsDefinedByPresentation.lift_eq_iff`,
  `Semigroup.IsDefinedByPresentation.lift_eq_iff_exists_elementarySeq`,
  `Semigroup.IsDefinedByPresentation.mulEquiv`, `Semigroup.IsDefinedByPresentation.desc`,
  `Semigroup.IsDefinedByPresentation.desc_surjective`,
  `Semigroup.IsDefinedByPresentation.existsUnique_mulHom_of_rel`: presentations defining `S` via
  `θ : A → S`, canonical isomorphism `PresentedSemigroup R ≃* S`, and universal factorization.
- `Semigroup.IsFinitelyPresented`, `Semigroup.mulEquiv_isFinitelyPresented_iff`,
  `Semigroup.isFinitelyPresented_iff_exists_finite_presentation`,
  `Semigroup.isFinitelyPresented_iff_exists_isDefinedByPresentation`,
  `Semigroup.IsFinitelyPresented.isMulFG`, `Subsemigroup.FG.of_isFinitelyPresented`,
  `Semigroup.isFinitelyPresented_of_isEmpty`, `Semigroup.isFinitelyPresented_of_finite`,
  `Semigroup.isFinitelyPresented_freeSemigroup`,
  `Semigroup.IsFinitelyPresented.exists_finite_rels_of_surjective`,
  `Semigroup.IsFinitelyPresented.of_retract`: universe-polymorphic characterizations, finite
  generation, standard examples, Tietze generator invariance, and retract permanence.
- `Semigroup.idealComplIncl`, `Semigroup.idealComplRels`,
  `Semigroup.IsTwoSidedIdeal.toIdealComplWord`,
  `Semigroup.IsDefinedByPresentation.mem_and_lift_notMem_iff_idealComplRels`,
  `Semigroup.IsDefinedByPresentation.con_toIdealComplWord_of_lift_eq`,
  `Semigroup.IsDefinedByPresentation.existsUnique_idealCompl_con`,
  `Semigroup.IsDefinedByPresentation.lift_idealCompl_eq_of_isDefinedByPresentation`,
  `Semigroup.IsDefinedByPresentation.exists_idealComplIncl_and_lift_eq`,
  `Semigroup.IsDefinedByPresentation.lift_eq_of_lift_eq_of_notMem`: restriction of a presentation
  outside a two-sided ideal.

## References

* Jung Won Cho, Nik Ruskuc, *On Finite Presentability of Subsemigroups of the Monogenic Free
  Inverse Semigroup*, arXiv:2404.05244 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
universe u v w

/-! ### 1. Elementary Rewriting on `FreeSemigroup` -/

namespace SemigroupPresentation
section ElementaryRewriting
variable {A : Type u}

/-- Symmetric membership in a set of semigroup defining relations: `(r, s) ∈ R ∨ (s, r) ∈ R`. -/
def SymmMem (R : Set (FreeSemigroup A × FreeSemigroup A)) (r s : FreeSemigroup A) : Prop :=
  (r, s) ∈ R ∨ (s, r) ∈ R

lemma symmMem_def (R : Set (FreeSemigroup A × FreeSemigroup A)) (r s : FreeSemigroup A) :
    SymmMem R r s = ((r, s) ∈ R ∨ (s, r) ∈ R) := rfl

/-- A single elementary Thue rewriting step `u ↔_R v` on `FreeSemigroup A`: `u = p r q` and
`v = p s q` as letter lists for contexts `p, q : FreeMonoid A` and `SymmMem R r s`. -/
def IsElementaryStep (R : Set (FreeSemigroup A × FreeSemigroup A)) (u v : FreeSemigroup A) : Prop :=
  ∃ (p q : FreeMonoid A) (r s : FreeSemigroup A), SymmMem R r s ∧
    u.toList = p.toList ++ r.toList ++ q.toList ∧ v.toList = p.toList ++ s.toList ++ q.toList

lemma isElementaryStep_def (R : Set (FreeSemigroup A × FreeSemigroup A)) (u v : FreeSemigroup A) :
    IsElementaryStep R u v = ∃ (p q : FreeMonoid A) (r s : FreeSemigroup A), SymmMem R r s ∧
      u.toList = p.toList ++ r.toList ++ q.toList ∧
      v.toList = p.toList ++ s.toList ++ q.toList := rfl

section RelsAPI
variable {R R' : Set (FreeSemigroup A × FreeSemigroup A)}
@[simp, grind =] theorem symmMem_iff {r s : FreeSemigroup A} :
    SymmMem R r s ↔ (r, s) ∈ R ∨ (s, r) ∈ R := Iff.rfl

/-- `SymmMem R` is symmetric. -/
theorem SymmMem.symm {r s : FreeSemigroup A} (h : SymmMem R r s) : SymmMem R s r := Or.symm h

/-- `SymmMem` is monotone in the relation set `R`. -/
theorem SymmMem.mono {r s : FreeSemigroup A} (hsub : R ⊆ R') (h : SymmMem R r s) : SymmMem R' r s :=
  h.imp (fun hr ↦ hsub hr) fun hsr ↦ hsub hsr

/-- Symmetric membership in `R` implies congruence modulo `SemigroupPresentation.con R`. -/
theorem SymmMem.con {r s : FreeSemigroup A} (h : SymmMem R r s) :
    SemigroupPresentation.con R r s :=
  h.elim con_of_mem fun hsr ↦ (SemigroupPresentation.con R).symm (con_of_mem hsr)

@[simp, grind =] theorem isElementaryStep_iff {u v : FreeSemigroup A} :
    IsElementaryStep R u v ↔ ∃ (p q : FreeMonoid A) (r s : FreeSemigroup A), SymmMem R r s ∧
      u.toList = p.toList ++ r.toList ++ q.toList ∧
      v.toList = p.toList ++ s.toList ++ q.toList := Iff.rfl

/-- An elementary `R`-rewriting step is symmetric. -/
theorem IsElementaryStep.symm {u v : FreeSemigroup A} (h : IsElementaryStep R u v) :
    IsElementaryStep R v u :=
  let ⟨p, q, r, s, hrs, hu, hv⟩ := h; ⟨p, q, s, r, hrs.symm, hv, hu⟩

/-- Elementary rewriting steps are monotone in the defining relation set `R`. -/
theorem IsElementaryStep.mono {u v : FreeSemigroup A} (hsub : R ⊆ R') (h : IsElementaryStep R u v) :
    IsElementaryStep R' u v :=
  let ⟨p, q, r, s, hrs, hu, hv⟩ := h; ⟨p, q, r, s, hrs.mono hsub, hu, hv⟩

/-- Any pair related by `SymmMem R` forms an elementary `R`-step with empty contexts. -/
theorem IsElementaryStep.of_symmMem {r s : FreeSemigroup A} (h : SymmMem R r s) :
    IsElementaryStep R r s := ⟨1, 1, r, s, h, by simp, by simp⟩

/-- Left multiplication in `FreeSemigroup A` preserves elementary `R`-rewriting steps. -/
theorem IsElementaryStep.mul_left {u v : FreeSemigroup A} (w : FreeSemigroup A)
    (h : IsElementaryStep R u v) : IsElementaryStep R (w * u) (w * v) :=
  let ⟨p, q, r, s, hrs, hu, hv⟩ := h
  ⟨FreeMonoid.ofList w.toList * p, q, r, s, hrs,
    by simp [FreeSemigroup.toList_mul, hu, List.append_assoc],
    by simp [FreeSemigroup.toList_mul, hv, List.append_assoc]⟩

/-- Right multiplication in `FreeSemigroup A` preserves elementary `R`-rewriting steps. -/
theorem IsElementaryStep.mul_right {u v : FreeSemigroup A} (h : IsElementaryStep R u v)
    (w : FreeSemigroup A) : IsElementaryStep R (u * w) (v * w) :=
  let ⟨p, q, r, s, hrs, hu, hv⟩ := h
  ⟨p, q * FreeMonoid.ofList w.toList, r, s, hrs,
    by simp [FreeSemigroup.toList_mul, hu, List.append_assoc],
    by simp [FreeSemigroup.toList_mul, hv, List.append_assoc]⟩

/-- Four-case nonempty context characterization of `IsElementaryStep R u v` in `FreeSemigroup A`. -/
theorem isElementaryStep_iff_cases {u v : FreeSemigroup A} :
    IsElementaryStep R u v ↔ ∃ r s : FreeSemigroup A, SymmMem R r s ∧
      ((u = r ∧ v = s) ∨ (∃ p : FreeSemigroup A, u = p * r ∧ v = p * s) ∨
       (∃ q : FreeSemigroup A, u = r * q ∧ v = s * q) ∨
       (∃ p q : FreeSemigroup A, u = p * r * q ∧ v = p * s * q)) := by
  refine ⟨?_, fun ⟨r, s, hrs, h⟩ ↦ ?_⟩
  · rintro ⟨p, q, r, s, hrs, hu, hv⟩; refine ⟨r, s, hrs, ?_⟩
    rcases hp : p.toList with _ | ⟨hp_hd, hp_tl⟩ <;> rcases hq : q.toList with _ | ⟨hq_hd, hq_tl⟩
    · simp only [hp, hq, List.nil_append, List.append_nil] at hu hv
      exact Or.inl ⟨FreeSemigroup.toList_injective hu, FreeSemigroup.toList_injective hv⟩
    · let q' : FreeSemigroup A := ⟨hq_hd, hq_tl⟩
      simp only [hp, hq, show hq_hd :: hq_tl = q'.toList from rfl, List.nil_append,
        ← FreeSemigroup.toList_mul] at hu hv
      exact Or.inr <| Or.inr <| Or.inl
        ⟨q', FreeSemigroup.toList_injective hu, FreeSemigroup.toList_injective hv⟩
    · let p' : FreeSemigroup A := ⟨hp_hd, hp_tl⟩
      simp only [hp, hq, show hp_hd :: hp_tl = p'.toList from rfl, List.append_nil,
        ← FreeSemigroup.toList_mul] at hu hv
      exact Or.inr <| Or.inl
        ⟨p', FreeSemigroup.toList_injective hu, FreeSemigroup.toList_injective hv⟩
    · let p' : FreeSemigroup A := ⟨hp_hd, hp_tl⟩; let q' : FreeSemigroup A := ⟨hq_hd, hq_tl⟩
      simp only [hp, hq, show hp_hd :: hp_tl = p'.toList from rfl,
        show hq_hd :: hq_tl = q'.toList from rfl, ← FreeSemigroup.toList_mul] at hu hv
      exact Or.inr <| Or.inr <| Or.inr
        ⟨p', q', FreeSemigroup.toList_injective hu, FreeSemigroup.toList_injective hv⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩
    · exact IsElementaryStep.of_symmMem hrs
    · exact (IsElementaryStep.of_symmMem hrs).mul_left p
    · exact (IsElementaryStep.of_symmMem hrs).mul_right q
    · exact ((IsElementaryStep.of_symmMem hrs).mul_left p).mul_right q

/-- Every elementary `R`-rewriting step relates words congruent modulo
`SemigroupPresentation.con R`. -/
theorem IsElementaryStep.con {u v : FreeSemigroup A} (h : IsElementaryStep R u v) :
    SemigroupPresentation.con R u v := by
  rcases isElementaryStep_iff_cases.mp h with
    ⟨r, s, hrs, ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩⟩
  · exact hrs.con
  · exact (SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl p) hrs.con
  · exact (SemigroupPresentation.con R).mul hrs.con ((SemigroupPresentation.con R).refl q)
  · exact (SemigroupPresentation.con R).mul
      ((SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl p) hrs.con)
      ((SemigroupPresentation.con R).refl q)

private def stepCon (R : Set (FreeSemigroup A × FreeSemigroup A)) : Con (FreeSemigroup A) where
  r := Relation.ReflTransGen (IsElementaryStep R)
  iseqv := ⟨fun _ ↦ .refl, fun h ↦ by
      induction h with
      | refl => exact .refl
      | tail _ hab ih => exact (Relation.ReflTransGen.single hab.symm).trans ih,
    fun h₁ h₂ ↦ h₁.trans h₂⟩
  mul' {a₁ b₁ a₂ b₂} h₁ h₂ :=
    (h₁.lift (· * a₂) fun _ _ h ↦ h.mul_right a₂).trans
      (h₂.lift (b₁ * ·) fun _ _ h ↦ h.mul_left b₁)

/-- Thue's theorem (`ReflTransGen` form): `SemigroupPresentation.con R` coincides with the
reflexive-transitive closure of `IsElementaryStep R`. -/
theorem con_iff_reflTransGen_isElementaryStep {u v : FreeSemigroup A} :
    SemigroupPresentation.con R u v ↔ Relation.ReflTransGen (IsElementaryStep R) u v := by
  refine ⟨fun h ↦ (Con.conGen_le (c := stepCon R)).mpr
      (fun _ _ huv ↦ Relation.ReflTransGen.single (IsElementaryStep.of_symmMem (Or.inl huv))) h,
    fun h ↦ ?_⟩
  induction h with
  | refl => exact (SemigroupPresentation.con R).refl u
  | tail _ hstep ih => exact (SemigroupPresentation.con R).trans ih hstep.con

private lemma reflTransGen_iff_exists_finSeq {α : Type*} {r : α → α → Prop} {u v : α} :
    Relation.ReflTransGen r u v ↔ ∃ (n : ℕ) (w : Fin (n + 1) → α),
      w 0 = u ∧ w (Fin.last n) = v ∧ ∀ i : Fin n, r (w i.castSucc) (w i.succ) := by
  constructor
  · intro h; induction h with
    | refl => exact ⟨0, fun _ ↦ u, rfl, rfl, fun i ↦ Fin.elim0 i⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨n, w, hw0, hwn, hstep⟩
      refine ⟨n + 1, Fin.snoc w c, ?_, by simp, fun i ↦ ?_⟩
      · simpa only [← Fin.castSucc_zero, Fin.snoc_castSucc] using hw0
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_castSucc, hwn, Fin.succ_last, Fin.snoc_last]; exact hbc
        · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]; exact hstep j
  · rintro ⟨n, w, hw0, hwn, hstep⟩; induction n generalizing v with
    | zero => cases hw0.symm.trans hwn; exact .refl
    | succ n ih =>
      exact (ih (w := fun i ↦ w i.castSucc) hw0 rfl fun i ↦ by
        simpa only [Fin.succ_castSucc] using hstep i.castSucc).tail
        (by simpa only [Fin.succ_last, hwn] using hstep (Fin.last n))

/-- Thue's elementary-sequence theorem: `SemigroupPresentation.con R u v` holds iff an indexed
finite sequence `w₀, …, wₙ` of elementary `R`-steps joins `u` to `v`. -/
theorem con_iff_exists_elementarySeq {u v : FreeSemigroup A} :
    SemigroupPresentation.con R u v ↔ ∃ (n : ℕ) (w : Fin (n + 1) → FreeSemigroup A),
      w 0 = u ∧ w (Fin.last n) = v ∧ ∀ i : Fin n, IsElementaryStep R (w i.castSucc) (w i.succ) :=
  con_iff_reflTransGen_isElementaryStep.trans reflTransGen_iff_exists_finSeq

/-- Monotonicity of `SemigroupPresentation.con` in the defining relation set. -/
theorem con_mono (h : R ⊆ R') : SemigroupPresentation.con R ≤ SemigroupPresentation.con R' :=
  Con.conGen_le.mpr fun _ _ huv ↦ con_of_mem (h huv)

/-- Compactness of `SemigroupPresentation.con`: `con R u v` holds iff `con F u v` holds for some
finite subset `F ⊆ R`. -/
theorem con_iff_exists_finite_subset {u v : FreeSemigroup A} :
    SemigroupPresentation.con R u v ↔ ∃ F ⊆ R, F.Finite ∧ SemigroupPresentation.con F u v := by
  refine ⟨fun h ↦ ?_, fun ⟨F, hFR, _, hF⟩ ↦ con_mono hFR hF⟩
  rcases con_iff_exists_elementarySeq.mp h with ⟨n, w, hw0, hwn, hstep⟩
  have hpair : ∀ i : Fin n, ∃ pair ∈ R, IsElementaryStep {pair} (w i.castSucc) (w i.succ) :=
    fun i ↦ by
      rcases hstep i with ⟨p, q, r, s, (hr | hsr), hu, hv⟩
      · exact ⟨(r, s), hr, p, q, r, s, Or.inl rfl, hu, hv⟩
      · exact ⟨(s, r), hsr, p, q, r, s, Or.inr rfl, hu, hv⟩
  choose pair hpairR hpairStep using hpair
  exact ⟨Set.range pair, Set.range_subset_iff.mpr hpairR, Set.finite_range pair,
    con_iff_exists_elementarySeq.mpr ⟨n, w, hw0, hwn, fun i ↦
      (hpairStep i).mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)⟩⟩
end RelsAPI
end ElementaryRewriting

section MapRels
variable {A : Type u} {B : Type v}
/-- Pushforward of a set of semigroup defining relations along an alphabet map `f : A → B`. -/
def mapRels (f : A → B) (R : Set (FreeSemigroup A × FreeSemigroup A)) :
    Set (FreeSemigroup B × FreeSemigroup B) :=
  Prod.map (FreeSemigroup.map f) (FreeSemigroup.map f) '' R

lemma mapRels_def (f : A → B) (R : Set (FreeSemigroup A × FreeSemigroup A)) :
    mapRels f R = Prod.map (FreeSemigroup.map f) (FreeSemigroup.map f) '' R := rfl

@[simp, grind =] theorem mem_mapRels_iff {f : A → B} {R : Set (FreeSemigroup A × FreeSemigroup A)}
    {p : FreeSemigroup B × FreeSemigroup B} :
    p ∈ mapRels f R ↔ ∃ q ∈ R, FreeSemigroup.map f q.1 = p.1 ∧ FreeSemigroup.map f q.2 = p.2 :=
  ⟨fun ⟨q, hq, hEq⟩ ↦ ⟨q, hq, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩,
   fun ⟨q, hq, h1, h2⟩ ↦ ⟨q, hq, Prod.ext h1 h2⟩⟩

/-- Pushing forward a finite relation set `R` along `f : A → B` preserves finiteness. -/
theorem finite_mapRels (f : A → B) {R : Set (FreeSemigroup A × FreeSemigroup A)} (hR : R.Finite) :
    (mapRels f R).Finite := hR.image _
end MapRels
end SemigroupPresentation

namespace PresentedSemigroup
section CongrEquiv
variable {A : Type u} {B : Type v}
private lemma lift_of_map_eq_mk_map (f : A → B) (R' : Set (FreeSemigroup B × FreeSemigroup B))
    (w : FreeSemigroup A) :
    FreeSemigroup.lift (fun a ↦ of R' (f a)) w = mk R' (FreeSemigroup.map f w) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp only [map_mul, FreeSemigroup.lift_of, ihy]; rfl

/-- Isomorphism of presented semigroups induced by a bijection `e : A ≃ B` of alphabets. -/
def congrEquiv (e : A ≃ B) (R : Set (FreeSemigroup A × FreeSemigroup A)) :
    PresentedSemigroup R ≃* PresentedSemigroup (SemigroupPresentation.mapRels e R) :=
  let R' := SemigroupPresentation.mapRels e R
  let fwd : PresentedSemigroup R →ₙ* PresentedSemigroup R' :=
    lift (fun a ↦ of R' (e a)) fun u v huv ↦ by
      rw [lift_of_map_eq_mk_map, lift_of_map_eq_mk_map]; exact mk_eq_mk_of_mem ⟨(u, v), huv, rfl⟩
  let bwd : PresentedSemigroup R' →ₙ* PresentedSemigroup R :=
    lift (fun b ↦ of R (e.symm b)) fun _ _ huv ↦ by
      rcases huv with ⟨⟨u₀, v₀⟩, hm, hEq⟩; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [lift_of_map_eq_mk_map, lift_of_map_eq_mk_map]
      have hmap : ∀ w : FreeSemigroup A, FreeSemigroup.map e.symm (FreeSemigroup.map e w) = w :=
        fun w ↦ DFunLike.congr_fun
          (FreeSemigroup.hom_ext (funext fun x ↦ congrArg FreeSemigroup.of (e.symm_apply_apply x)) :
            (FreeSemigroup.map e.symm).comp (FreeSemigroup.map e) = MulHom.id _) w
      rw [hmap u₀, hmap v₀]; exact mk_eq_mk_of_mem hm
  MulHom.toMulEquiv fwd bwd
    (PresentedSemigroup.ext fun a ↦ by
      change bwd (fwd (of R a)) = of R a; simp only [fwd, bwd, lift_of, Equiv.symm_apply_apply])
    (PresentedSemigroup.ext fun b ↦ by
      change fwd (bwd (of R' b)) = of R' b; simp only [fwd, bwd, lift_of, Equiv.apply_symm_apply])

@[simp, grind =] theorem congrEquiv_apply_of (e : A ≃ B)
    (R : Set (FreeSemigroup A × FreeSemigroup A)) (a : A) :
    congrEquiv e R (of R a) = of (SemigroupPresentation.mapRels e R) (e a) := rfl

@[simp, grind =] theorem congrEquiv_apply_mk (e : A ≃ B)
    (R : Set (FreeSemigroup A × FreeSemigroup A)) (w : FreeSemigroup A) :
    congrEquiv e R (mk R w) = mk (SemigroupPresentation.mapRels e R) (FreeSemigroup.map e w) :=
  lift_of_map_eq_mk_map e _ w

@[simp, grind =] theorem congrEquiv_symm_apply_of (e : A ≃ B)
    (R : Set (FreeSemigroup A × FreeSemigroup A)) (b : B) :
    (congrEquiv e R).symm (of (SemigroupPresentation.mapRels e R) b) = of R (e.symm b) := rfl

@[simp, grind =] theorem congrEquiv_symm_apply_mk (e : A ≃ B)
    (R : Set (FreeSemigroup A × FreeSemigroup A)) (w : FreeSemigroup B) :
    (congrEquiv e R).symm (mk (SemigroupPresentation.mapRels e R) w) =
      mk R (FreeSemigroup.map e.symm w) :=
  lift_of_map_eq_mk_map e.symm _ w
end CongrEquiv
end PresentedSemigroup

/-! ### 2. Presentations Defining a Semigroup and Finite Presentability -/

namespace Semigroup
section DefinedByPresentation
/-- A semigroup `S` is *defined by* `⟨A | R⟩` via `θ : A → S` if `FreeSemigroup.lift θ` is
surjective with kernel congruence `SemigroupPresentation.con R`. -/
def IsDefinedByPresentation {A : Type u} (S : Type v) [Semigroup S]
    (R : Set (FreeSemigroup A × FreeSemigroup A)) (θ : A → S) : Prop :=
  Function.Surjective (FreeSemigroup.lift θ) ∧
    Con.ker (FreeSemigroup.lift θ) = SemigroupPresentation.con R

lemma isDefinedByPresentation_def {A : Type u} (S : Type v) [Semigroup S]
    (R : Set (FreeSemigroup A × FreeSemigroup A)) (θ : A → S) :
    IsDefinedByPresentation S R θ = (Function.Surjective (FreeSemigroup.lift θ) ∧
      Con.ker (FreeSemigroup.lift θ) = SemigroupPresentation.con R) := rfl

variable {A : Type u} {S : Type v} {T : Type w} [Semigroup S] [Semigroup T]
  {R : Set (FreeSemigroup A × FreeSemigroup A)} {θ : A → S}
@[simp, grind =] theorem isDefinedByPresentation_iff :
    IsDefinedByPresentation S R θ ↔ Function.Surjective (FreeSemigroup.lift θ) ∧
      Con.ker (FreeSemigroup.lift θ) = SemigroupPresentation.con R := Iff.rfl

/-- Constructor criterion for `IsDefinedByPresentation` via surjectivity, soundness, and
completeness. -/
theorem isDefinedByPresentation_iff_surjective_and_forall :
    IsDefinedByPresentation S R θ ↔ Function.Surjective (FreeSemigroup.lift θ) ∧
      (∀ u v, (u, v) ∈ R → FreeSemigroup.lift θ u = FreeSemigroup.lift θ v) ∧
      (∀ u v, FreeSemigroup.lift θ u = FreeSemigroup.lift θ v →
        SemigroupPresentation.con R u v) :=
  ⟨fun ⟨hsurj, hker⟩ ↦ ⟨hsurj,
      fun u v huv ↦ show Con.ker (FreeSemigroup.lift θ) u v from
        hker ▸ SemigroupPresentation.con_of_mem huv, fun _ _ hEq ↦ hker ▸ hEq⟩,
   fun ⟨hsurj, hsound, hcomp⟩ ↦ ⟨hsurj, le_antisymm (fun u v hEq ↦ hcomp u v hEq)
     (Con.conGen_le.mpr fun u v huv ↦ hsound u v huv)⟩⟩

/-- If `S` is defined by `⟨A | R⟩` via `θ`, then `FreeSemigroup.lift θ` is surjective. -/
theorem IsDefinedByPresentation.surjective_lift (h : IsDefinedByPresentation S R θ) :
    Function.Surjective (FreeSemigroup.lift θ) := h.1

/-- If `S` is defined by `⟨A | R⟩` via `θ`, the kernel congruence of `FreeSemigroup.lift θ` equals
`SemigroupPresentation.con R`. -/
theorem IsDefinedByPresentation.ker_lift_eq (h : IsDefinedByPresentation S R θ) :
    Con.ker (FreeSemigroup.lift θ) = SemigroupPresentation.con R := h.2

/-- Word equality under `FreeSemigroup.lift θ` coincides with `SemigroupPresentation.con R`. -/
theorem IsDefinedByPresentation.lift_eq_iff (h : IsDefinedByPresentation S R θ)
    {u v : FreeSemigroup A} :
    FreeSemigroup.lift θ u = FreeSemigroup.lift θ v ↔ SemigroupPresentation.con R u v := by
  change Con.ker (FreeSemigroup.lift θ) u v ↔ _; rw [h.2]

/-- Defining relations `(u, v) ∈ R` hold under `FreeSemigroup.lift θ`. -/
theorem IsDefinedByPresentation.lift_eq_of_mem (h : IsDefinedByPresentation S R θ)
    {u v : FreeSemigroup A} (huv : (u, v) ∈ R) :
    FreeSemigroup.lift θ u = FreeSemigroup.lift θ v :=
  h.lift_eq_iff.mpr (SemigroupPresentation.con_of_mem huv)

/-- Word equality under `FreeSemigroup.lift θ` holds iff an elementary `R`-sequence joins `u` to
`v`. -/
theorem IsDefinedByPresentation.lift_eq_iff_exists_elementarySeq
    (h : IsDefinedByPresentation S R θ) {u v : FreeSemigroup A} :
    FreeSemigroup.lift θ u = FreeSemigroup.lift θ v ↔
      ∃ (n : ℕ) (w : Fin (n + 1) → FreeSemigroup A), w 0 = u ∧ w (Fin.last n) = v ∧
        ∀ i : Fin n, SemigroupPresentation.IsElementaryStep R (w i.castSucc) (w i.succ) :=
  h.lift_eq_iff.trans SemigroupPresentation.con_iff_exists_elementarySeq

/-- `PresentedSemigroup R` is canonically defined by `R` via `PresentedSemigroup.of R`. -/
theorem isDefinedByPresentation_of (R : Set (FreeSemigroup A × FreeSemigroup A)) :
    IsDefinedByPresentation (PresentedSemigroup R) R (PresentedSemigroup.of R) := by
  have hmk : FreeSemigroup.lift (PresentedSemigroup.of R) = PresentedSemigroup.mk R :=
    FreeSemigroup.hom_ext rfl
  refine ⟨hmk ▸ PresentedSemigroup.surjective_mk R, ?_⟩
  ext u v; change FreeSemigroup.lift (PresentedSemigroup.of R) u =
    FreeSemigroup.lift (PresentedSemigroup.of R) v ↔ _
  rw [hmk, PresentedSemigroup.mk_eq_mk_iff]

/-- Transport of `IsDefinedByPresentation` along `e : S ≃* T`. -/
theorem IsDefinedByPresentation.of_mulEquiv (h : IsDefinedByPresentation S R θ) (e : S ≃* T) :
    IsDefinedByPresentation T R (e ∘ θ) := by
  have hcomp : FreeSemigroup.lift (e ∘ θ) = e.toMulHom.comp (FreeSemigroup.lift θ) :=
    FreeSemigroup.hom_ext rfl
  refine ⟨hcomp ▸ e.surjective.comp h.surjective_lift, ?_⟩
  ext u v; change FreeSemigroup.lift (e ∘ θ) u = FreeSemigroup.lift (e ∘ θ) v ↔ _
  rw [hcomp, MulHom.coe_comp, Function.comp_apply, Function.comp_apply, MulEquiv.coe_toMulHom,
    e.injective.eq_iff, h.lift_eq_iff]

/-- Canonical isomorphism `PresentedSemigroup R ≃* S` induced by `IsDefinedByPresentation S R θ`. -/
noncomputable def IsDefinedByPresentation.mulEquiv (h : IsDefinedByPresentation S R θ) :
    PresentedSemigroup R ≃* S :=
  PresentedSemigroup.mulEquivOfKer θ (fun _ _ huv ↦ h.lift_eq_of_mem huv)
    h.surjective_lift (fun _ _ hEq ↦ h.lift_eq_iff.mp hEq)

@[simp, grind =] theorem IsDefinedByPresentation.mulEquiv_apply_of
    (h : IsDefinedByPresentation S R θ) (a : A) :
    h.mulEquiv (PresentedSemigroup.of R a) = θ a := rfl

@[simp, grind =] theorem IsDefinedByPresentation.mulEquiv_apply_mk
    (h : IsDefinedByPresentation S R θ) (w : FreeSemigroup A) :
    h.mulEquiv (PresentedSemigroup.mk R w) = FreeSemigroup.lift θ w := rfl

@[simp] theorem IsDefinedByPresentation.mulEquiv_symm_apply_theta
    (h : IsDefinedByPresentation S R θ) (a : A) :
    h.mulEquiv.symm (θ a) = PresentedSemigroup.of R a :=
  h.mulEquiv.symm_apply_apply (PresentedSemigroup.of R a)

@[simp, grind =] theorem IsDefinedByPresentation.mulEquiv_symm_apply_lift
    (h : IsDefinedByPresentation S R θ) (w : FreeSemigroup A) :
    h.mulEquiv.symm (FreeSemigroup.lift θ w) = PresentedSemigroup.mk R w :=
  h.mulEquiv.symm_apply_apply (PresentedSemigroup.mk R w)

section Desc
variable (h : IsDefinedByPresentation S R θ) (φ : A → T)
  (hφ : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift φ u = FreeSemigroup.lift φ v)
/-- Universal descent homomorphism `S →ₙ* T` sending `θ a ↦ φ a` when `φ` respects `R`. -/
noncomputable def IsDefinedByPresentation.desc : S →ₙ* T :=
  (PresentedSemigroup.lift φ hφ).comp h.mulEquiv.symm.toMulHom

lemma IsDefinedByPresentation.desc_def :
    h.desc φ hφ = (PresentedSemigroup.lift φ hφ).comp h.mulEquiv.symm.toMulHom := rfl

@[simp] theorem IsDefinedByPresentation.desc_apply_theta (a : A) : h.desc φ hφ (θ a) = φ a := by
  rw [desc_def, MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom,
    h.mulEquiv_symm_apply_theta, PresentedSemigroup.lift_of]

@[simp, grind =] theorem IsDefinedByPresentation.desc_apply_lift (w : FreeSemigroup A) :
    h.desc φ hφ (FreeSemigroup.lift θ w) = FreeSemigroup.lift φ w := by
  rw [desc_def, MulHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMulHom,
    h.mulEquiv_symm_apply_lift, PresentedSemigroup.lift_mk]

@[simp] theorem IsDefinedByPresentation.desc_comp_lift :
    (h.desc φ hφ).comp (FreeSemigroup.lift θ) = FreeSemigroup.lift φ :=
  FreeSemigroup.hom_ext (funext (h.desc_apply_theta φ hφ))

/-- Uniqueness of the universal descent homomorphism `h.desc φ hφ` on `S`. -/
theorem IsDefinedByPresentation.desc_unique (ψ : S →ₙ* T) (hψ : ∀ a : A, ψ (θ a) = φ a) :
    ψ = h.desc φ hφ := by
  have hcomp : ψ.comp (FreeSemigroup.lift θ) = (h.desc φ hφ).comp (FreeSemigroup.lift θ) :=
    FreeSemigroup.hom_ext (funext fun a ↦ by
      change ψ (θ a) = h.desc φ hφ (θ a); rw [hψ a, h.desc_apply_theta])
  ext s; obtain ⟨w, rfl⟩ := h.surjective_lift s; exact DFunLike.congr_fun hcomp w
end Desc

/-- Surjectivity of `h.desc φ hφ` when `FreeSemigroup.lift φ` is surjective. -/
theorem IsDefinedByPresentation.desc_surjective (h : IsDefinedByPresentation S R θ)
    {φ : A → T} (hφ : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift φ u = FreeSemigroup.lift φ v)
    (hsurj : Function.Surjective (FreeSemigroup.lift φ)) :
    Function.Surjective (h.desc φ hφ) := fun t ↦
  let ⟨w, hw⟩ := hsurj t; ⟨FreeSemigroup.lift θ w, (h.desc_apply_lift φ hφ w).trans hw⟩

/-- Universal factorization: every `φ : A → T` respecting `R` extends uniquely along `θ`. -/
theorem IsDefinedByPresentation.existsUnique_mulHom_of_rel (h : IsDefinedByPresentation S R θ)
    {φ : A → T} (hφ : ∀ u v, (u, v) ∈ R → FreeSemigroup.lift φ u = FreeSemigroup.lift φ v) :
    ∃! ψ : S →ₙ* T, ∀ a : A, ψ (θ a) = φ a :=
  ⟨h.desc φ hφ, h.desc_apply_theta φ hφ, h.desc_unique φ hφ⟩
end DefinedByPresentation

section FinitelyPresented
/-- A semigroup `S` is *finitely presented* if `S ≃* PresentedSemigroup R` for finite `A, R`. -/
def IsFinitelyPresented (S : Type u) [Semigroup S] : Prop :=
  ∃ (A : Type) (_ : Fintype A) (R : Set (FreeSemigroup A × FreeSemigroup A)),
    R.Finite ∧ Nonempty (S ≃* PresentedSemigroup R)

lemma isFinitelyPresented_def (S : Type u) [Semigroup S] :
    IsFinitelyPresented S = ∃ (A : Type) (_ : Fintype A)
      (R : Set (FreeSemigroup A × FreeSemigroup A)),
      R.Finite ∧ Nonempty (S ≃* PresentedSemigroup R) := rfl

@[grind =] theorem isFinitelyPresented_iff {S : Type u} [Semigroup S] :
    IsFinitelyPresented S ↔ ∃ (A : Type) (_ : Fintype A)
      (R : Set (FreeSemigroup A × FreeSemigroup A)),
      R.Finite ∧ Nonempty (S ≃* PresentedSemigroup R) := Iff.rfl

/-- Finite presentability transfers along semigroup isomorphisms. -/
theorem IsFinitelyPresented.of_mulEquiv {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) (hS : IsFinitelyPresented S) : IsFinitelyPresented T :=
  let ⟨A, finA, R, hR, ⟨eS⟩⟩ := hS; ⟨A, finA, R, hR, ⟨e.symm.trans eS⟩⟩

/-- Isomorphic semigroups are simultaneously finitely presented or not. -/
theorem mulEquiv_isFinitelyPresented_iff {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (e : S ≃* T) : IsFinitelyPresented S ↔ IsFinitelyPresented T :=
  ⟨IsFinitelyPresented.of_mulEquiv e, IsFinitelyPresented.of_mulEquiv e.symm⟩

/-- Universe-polymorphic characterization of `IsFinitelyPresented S` over `A : Type v` with
`[Finite A]`. -/
theorem isFinitelyPresented_iff_exists_finite_presentation {S : Type u} [Semigroup S] :
    IsFinitelyPresented S ↔
      ∃ (A : Type v) (_ : Finite A) (R : Set (FreeSemigroup A × FreeSemigroup A)),
        R.Finite ∧ Nonempty (S ≃* PresentedSemigroup R) := by
  refine ⟨fun ⟨A, _, R, hR, ⟨eS⟩⟩ ↦ ?_, fun ⟨A, hfinA, R, hR, ⟨eS⟩⟩ ↦ ?_⟩
  · let eA : A ≃ ULift.{v} A := Equiv.ulift.symm
    exact ⟨ULift.{v} A, inferInstance, SemigroupPresentation.mapRels eA R,
      SemigroupPresentation.finite_mapRels eA hR, ⟨eS.trans (PresentedSemigroup.congrEquiv eA R)⟩⟩
  · have := hfinA; let eA : A ≃ Fin (Nat.card A) := Finite.equivFin A
    exact ⟨Fin (Nat.card A), inferInstance, SemigroupPresentation.mapRels eA R,
      SemigroupPresentation.finite_mapRels eA hR, ⟨eS.trans (PresentedSemigroup.congrEquiv eA R)⟩⟩

/-- Characterization of `IsFinitelyPresented S` via `IsDefinedByPresentation` on `A : Type v`. -/
theorem isFinitelyPresented_iff_exists_isDefinedByPresentation {S : Type u} [Semigroup S] :
    IsFinitelyPresented S ↔
      ∃ (A : Type v) (_ : Finite A) (R : Set (FreeSemigroup A × FreeSemigroup A)) (θ : A → S),
        R.Finite ∧ IsDefinedByPresentation S R θ := by
  rw [isFinitelyPresented_iff_exists_finite_presentation.{u, v}]
  exact ⟨fun ⟨A, hfinA, R, hR, ⟨eS⟩⟩ ↦ ⟨A, hfinA, R, eS.symm ∘ PresentedSemigroup.of R, hR,
      (isDefinedByPresentation_of R).of_mulEquiv eS.symm⟩,
    fun ⟨A, hfinA, R, _, hR, hDef⟩ ↦ ⟨A, hfinA, R, hR, ⟨hDef.mulEquiv.symm⟩⟩⟩

/-- Any semigroup defined by a finite presentation on a finite alphabet is finitely presented. -/
theorem IsDefinedByPresentation.isFinitelyPresented {A : Type v} {S : Type u}
    [Semigroup S] [Finite A] {R : Set (FreeSemigroup A × FreeSemigroup A)} {θ : A → S}
    (hR : R.Finite) (h : IsDefinedByPresentation S R θ) : IsFinitelyPresented S :=
  isFinitelyPresented_iff_exists_isDefinedByPresentation.{u, v}.mpr ⟨A, ‹_›, R, θ, hR, h⟩

/-- `PresentedSemigroup R` is finitely presented whenever `A` and `R` are finite. -/
theorem isFinitelyPresented_presentedSemigroup {A : Type u} [Finite A]
    {R : Set (FreeSemigroup A × FreeSemigroup A)} (hR : R.Finite) :
    IsFinitelyPresented (PresentedSemigroup R) :=
  (isDefinedByPresentation_of R).isFinitelyPresented hR
end FinitelyPresented

/-! ### 3. Finite Generation, Standard Examples, Tietze Invariance, and Retracts -/

section ExamplesAndPermanence
private lemma lift_mem_closure_range {A : Type u} {S : Type v} [Semigroup S]
    (θ : A → S) (w : FreeSemigroup A) :
    FreeSemigroup.lift θ w ∈ Subsemigroup.closure (Set.range θ) := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 a => exact Subsemigroup.subset_closure ⟨a, rfl⟩
  | ih2 _ _ ihx ihy => rw [map_mul]; exact (Subsemigroup.closure _).mul_mem ihx ihy

/-- Every finitely presented semigroup is finitely generated (`IsMulFG`). -/
theorem IsFinitelyPresented.isMulFG {S : Type u} [Semigroup S] (h : IsFinitelyPresented S) :
    IsMulFG S := by
  obtain ⟨A, hfinA, R, θ, -, hDef⟩ :=
    isFinitelyPresented_iff_exists_isDefinedByPresentation.{u, 0}.mp h
  have := hfinA
  refine isMulFG_iff_finite.mpr ⟨Set.range θ, Set.finite_range θ, eq_top_iff.mpr fun s _ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := hDef.surjective_lift s; exact lift_mem_closure_range θ w

/-- Any subsemigroup `T : Subsemigroup S` finitely presented as a semigroup satisfies `T.FG`. -/
theorem IsFinitelyPresented.subsemigroup_fg {S : Type u} [Semigroup S] {T : Subsemigroup S}
    (h : IsFinitelyPresented T) : T.FG := h.isMulFG

/-- Corollary in `Subsemigroup`: finite presentability of `T` implies `T.FG`. -/
theorem _root_.Subsemigroup.FG.of_isFinitelyPresented {S : Type u} [Semigroup S]
    {T : Subsemigroup S} (h : IsFinitelyPresented T) : T.FG := h.isMulFG

/-- Every empty semigroup is finitely presented (by `⟨Empty | ∅⟩`). -/
theorem isFinitelyPresented_of_isEmpty {S : Type u} [Semigroup S] [IsEmpty S] :
    IsFinitelyPresented S :=
  (isDefinedByPresentation_iff_surjective_and_forall.mpr
    ⟨fun s ↦ isEmptyElim s, fun _ _ h ↦ h.elim, fun u ↦ isEmptyElim u.head⟩ :
      IsDefinedByPresentation S (∅ : Set (FreeSemigroup Empty × FreeSemigroup Empty))
        isEmptyElim).isFinitelyPresented Set.finite_empty

/-- Every finite semigroup is finitely presented via its multiplication table. -/
theorem isFinitelyPresented_of_finite {S : Type u} [Semigroup S] [Finite S] :
    IsFinitelyPresented S := by
  let R : Set (FreeSemigroup S × FreeSemigroup S) :=
    Set.range fun p : S × S ↦
      (FreeSemigroup.of p.1 * FreeSemigroup.of p.2, FreeSemigroup.of (p.1 * p.2))
  have hred : ∀ w : FreeSemigroup S,
      SemigroupPresentation.con R w (FreeSemigroup.of (FreeSemigroup.lift id w)) := fun w ↦ by
    induction w using FreeSemigroup.recOnMul with
    | ih1 _ => exact (SemigroupPresentation.con R).refl _
    | ih2 a y _ ihy =>
      rw [map_mul (FreeSemigroup.lift id), FreeSemigroup.lift_of, id_eq]
      exact (SemigroupPresentation.con R).trans
        ((SemigroupPresentation.con R).mul ((SemigroupPresentation.con R).refl _) ihy)
        (SemigroupPresentation.con_of_mem ⟨(a, FreeSemigroup.lift id y), rfl⟩)
  exact (isDefinedByPresentation_iff_surjective_and_forall.mpr
    ⟨fun s ↦ ⟨FreeSemigroup.of s, rfl⟩, fun _ _ ⟨⟨_, _⟩, hEq⟩ ↦ by cases hEq; simp,
     fun u v hEq ↦ (SemigroupPresentation.con R).trans (hred u)
       (hEq ▸ (SemigroupPresentation.con R).symm (hred v))⟩ :
         IsDefinedByPresentation S R id).isFinitelyPresented (Set.finite_range _)

/-- `FreeSemigroup A` is defined by the empty relation set `∅` via `FreeSemigroup.of`. -/
theorem isDefinedByPresentation_freeSemigroup (A : Type u) :
    IsDefinedByPresentation (FreeSemigroup A) ∅ FreeSemigroup.of := by
  have hid : FreeSemigroup.lift (@FreeSemigroup.of A) = MulHom.id (FreeSemigroup A) :=
    FreeSemigroup.hom_ext rfl
  exact isDefinedByPresentation_iff_surjective_and_forall.mpr
    ⟨hid ▸ Function.surjective_id, fun _ _ h ↦ h.elim, fun u v hEq ↦ by
      have huv : u = v := by simpa only [hid, MulHom.id_apply] using hEq
      subst huv; exact (SemigroupPresentation.con ∅).refl u⟩

/-- Every finitely generated free semigroup `FreeSemigroup A` (`[Finite A]`) is finitely
presented. -/
theorem isFinitelyPresented_freeSemigroup (A : Type u) [Finite A] :
    IsFinitelyPresented (FreeSemigroup A) :=
  (isDefinedByPresentation_freeSemigroup A).isFinitelyPresented Set.finite_empty

/-- Tietze generator-change theorem: if `S` is finitely presented, then for any finite alphabet `B`
and `φ : B → S` with `FreeSemigroup.lift φ` surjective, some finite `R_B` defines `S` via `φ`. -/
theorem IsFinitelyPresented.exists_finite_rels_of_surjective
    {S : Type u} [Semigroup S] (hS : IsFinitelyPresented S)
    {B : Type v} [Finite B] (φ : B → S) (hφ : Function.Surjective (FreeSemigroup.lift φ)) :
    ∃ R_B : Set (FreeSemigroup B × FreeSemigroup B),
      R_B.Finite ∧ IsDefinedByPresentation S R_B φ := by
  obtain ⟨A, hfinA, R, θ, hRfin, hDef⟩ :=
    isFinitelyPresented_iff_exists_isDefinedByPresentation.{u, 0}.mp hS
  have := hfinA
  choose wA hwA using fun a : A ↦ hφ (θ a)
  choose wB hwB using fun b : B ↦ hDef.surjective_lift (φ b)
  let α : FreeSemigroup A →ₙ* FreeSemigroup B := FreeSemigroup.lift wA
  let β : FreeSemigroup B →ₙ* FreeSemigroup A := FreeSemigroup.lift wB
  have hφα : (FreeSemigroup.lift φ).comp α = FreeSemigroup.lift θ :=
    FreeSemigroup.hom_ext (funext hwA)
  have hθβ : (FreeSemigroup.lift θ).comp β = FreeSemigroup.lift φ :=
    FreeSemigroup.hom_ext (funext hwB)
  let R_B : Set (FreeSemigroup B × FreeSemigroup B) :=
    ((fun p : FreeSemigroup A × FreeSemigroup A ↦ (α p.1, α p.2)) '' R) ∪
      Set.range fun b : B ↦ (FreeSemigroup.of b, α (wB b))
  refine ⟨R_B, (hRfin.image _).union (Set.finite_range _),
    isDefinedByPresentation_iff_surjective_and_forall.mpr ⟨hφ, ?_, ?_⟩⟩
  · rintro u v (⟨⟨r, s⟩, hrs, hEq⟩ | ⟨b, hEq⟩)
    · cases hEq; exact (DFunLike.congr_fun hφα r).trans
        ((hDef.lift_eq_of_mem hrs).trans (DFunLike.congr_fun hφα s).symm)
    · cases hEq; have hb := DFunLike.congr_fun hφα (wB b)
      simp only [MulHom.coe_comp, Function.comp_apply, FreeSemigroup.lift_of] at hb ⊢
      exact (hb.trans (hwB b)).symm
  · intro u v huv
    have hret : ∀ w : FreeSemigroup B, SemigroupPresentation.con R_B w (α (β w)) := fun w ↦ by
      induction w using FreeSemigroup.recOnMul with
      | ih1 b => exact SemigroupPresentation.con_of_mem (Or.inr ⟨b, rfl⟩)
      | ih2 b y _ ihy =>
        rw [map_mul β, map_mul α, show β (FreeSemigroup.of b) = wB b from rfl]
        exact (SemigroupPresentation.con R_B).mul
          (SemigroupPresentation.con_of_mem (Or.inr ⟨b, rfl⟩)) ihy
    have hpush : SemigroupPresentation.con R ≤
        Con.comap α (map_mul α) (SemigroupPresentation.con R_B) :=
      Con.conGen_le.mpr fun r s hrs ↦
        SemigroupPresentation.con_of_mem (Or.inl ⟨(r, s), hrs, rfl⟩)
    have hβuv : FreeSemigroup.lift θ (β u) = FreeSemigroup.lift θ (β v) :=
      (DFunLike.congr_fun hθβ u).trans (huv.trans (DFunLike.congr_fun hθβ v).symm)
    exact (SemigroupPresentation.con R_B).trans (hret u)
      ((SemigroupPresentation.con R_B).trans (hpush (hDef.lift_eq_iff.mp hβuv))
        ((SemigroupPresentation.con R_B).symm (hret v)))

/-- Every semigroup retract of a finitely presented semigroup is finitely presented. -/
theorem IsFinitelyPresented.of_retract {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (hS : IsFinitelyPresented S) (r : S →ₙ* T) (i : T →ₙ* S) (hri : ∀ t : T, r (i t) = t) :
    IsFinitelyPresented T := by
  obtain ⟨A, hfinA, R, θ, hRfin, hDef⟩ :=
    isFinitelyPresented_iff_exists_isDefinedByPresentation.{u, 0}.mp hS
  have := hfinA; let φ : A → T := fun a ↦ r (θ a)
  have hφ_comp : FreeSemigroup.lift φ = r.comp (FreeSemigroup.lift θ) := FreeSemigroup.hom_ext rfl
  have hφ_surj : Function.Surjective (FreeSemigroup.lift φ) := fun t ↦
    let ⟨u, hu⟩ := hDef.surjective_lift (i t)
    ⟨u, by rw [hφ_comp, MulHom.coe_comp, Function.comp_apply, hu, hri t]⟩
  choose z hz using fun a : A ↦ hDef.surjective_lift (i (φ a))
  let η : FreeSemigroup A →ₙ* FreeSemigroup A := FreeSemigroup.lift z
  have hθη : (FreeSemigroup.lift θ).comp η = i.comp (FreeSemigroup.lift φ) :=
    FreeSemigroup.hom_ext (funext hz)
  let R_T : Set (FreeSemigroup A × FreeSemigroup A) :=
    R ∪ Set.range fun a : A ↦ (FreeSemigroup.of a, z a)
  refine (isDefinedByPresentation_iff_surjective_and_forall.mpr ⟨hφ_surj, ?_, ?_⟩ :
      IsDefinedByPresentation T R_T φ).isFinitelyPresented (hRfin.union (Set.finite_range _))
  · rintro u v (huv | ⟨a, hEq⟩)
    · rw [hφ_comp, MulHom.coe_comp, Function.comp_apply, Function.comp_apply,
        hDef.lift_eq_of_mem huv]
    · cases hEq; rw [FreeSemigroup.lift_of, hφ_comp, MulHom.coe_comp, Function.comp_apply,
        hz a, hri (φ a)]
  · intro u v huv
    have hret : ∀ w : FreeSemigroup A, SemigroupPresentation.con R_T w (η w) := fun w ↦ by
      induction w using FreeSemigroup.recOnMul with
      | ih1 a => exact SemigroupPresentation.con_of_mem (Or.inr ⟨a, rfl⟩)
      | ih2 a y _ ihy =>
        rw [map_mul η, show η (FreeSemigroup.of a) = z a from rfl]
        exact (SemigroupPresentation.con R_T).mul
          (SemigroupPresentation.con_of_mem (Or.inr ⟨a, rfl⟩)) ihy
    have hηuv : FreeSemigroup.lift θ (η u) = FreeSemigroup.lift θ (η v) :=
      (DFunLike.congr_fun hθη u).trans ((congrArg i huv).trans (DFunLike.congr_fun hθη v).symm)
    exact (SemigroupPresentation.con R_T).trans (hret u)
      ((SemigroupPresentation.con R_T).trans
        (SemigroupPresentation.con_mono Set.subset_union_left (hDef.lift_eq_iff.mp hηuv))
        ((SemigroupPresentation.con R_T).symm (hret v)))
end ExamplesAndPermanence

/-! ### 4. Ideal-Complement Presentation Restriction -/

section IdealComplIncl
variable {A : Type u} {S : Type v}
/-- Canonical word inclusion `FreeSemigroup {a : A // θ a ∉ I} →ₙ* FreeSemigroup A`. -/
def idealComplIncl (I : Set S) (θ : A → S) :
    FreeSemigroup {a : A // θ a ∉ I} →ₙ* FreeSemigroup A :=
  FreeSemigroup.lift fun a ↦ FreeSemigroup.of a.val

lemma idealComplIncl_def (I : Set S) (θ : A → S) :
    idealComplIncl I θ = FreeSemigroup.lift fun a ↦ FreeSemigroup.of a.val := rfl

@[simp, grind =] theorem idealComplIncl_of (I : Set S) (θ : A → S) (a : {a : A // θ a ∉ I}) :
    idealComplIncl I θ (FreeSemigroup.of a) = FreeSemigroup.of a.val := rfl

/-- Letter list of `idealComplIncl I θ w` obtained by mapping `Subtype.val` across `w.toList`. -/
theorem toList_idealComplIncl (I : Set S) (θ : A → S)
    (w : FreeSemigroup {a : A // θ a ∉ I}) :
    (idealComplIncl I θ w).toList = w.toList.map Subtype.val := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => rfl
  | ih2 _ _ _ ihy => simp only [map_mul, idealComplIncl_of, FreeSemigroup.toList_mul,
      FreeSemigroup.toList_of, ihy, List.map_append, List.map_cons, List.map_nil]

/-- The word inclusion `idealComplIncl I θ` is injective. -/
theorem idealComplIncl_injective (I : Set S) (θ : A → S) :
    Function.Injective (idealComplIncl I θ) := fun _ _ h ↦
  FreeSemigroup.toList_injective <| List.map_injective_iff.mpr Subtype.val_injective <| by
    rw [← toList_idealComplIncl, ← toList_idealComplIncl, h]

@[simp, grind =] theorem lift_idealComplIncl {U : Type*} [Semigroup U] (I : Set S) (θ : A → S)
    (ψ : A → U) (w : FreeSemigroup {a : A // θ a ∉ I}) :
    FreeSemigroup.lift ψ (idealComplIncl I θ w) =
      FreeSemigroup.lift (fun a : {a : A // θ a ∉ I} ↦ ψ a.val) w :=
  DFunLike.congr_fun (FreeSemigroup.hom_ext rfl :
    (FreeSemigroup.lift ψ).comp (idealComplIncl I θ) =
      FreeSemigroup.lift fun a : {a : A // θ a ∉ I} ↦ ψ a.val) w
end IdealComplIncl

section IdealComplement
variable {A : Type u} {S : Type v} {T : Type w} [Semigroup S] [Semigroup T]
/-- Restricted defining relations `R_C = {(r, s) ∈ R : rθ = sθ ∈ S \ I}` pulled back to
`FreeSemigroup {a : A // θ a ∉ I}`. -/
def idealComplRels (I : Set S) (R : Set (FreeSemigroup A × FreeSemigroup A)) (θ : A → S) :
    Set (FreeSemigroup {a : A // θ a ∉ I} × FreeSemigroup {a : A // θ a ∉ I}) :=
  {p | (idealComplIncl I θ p.1, idealComplIncl I θ p.2) ∈ R ∧
    FreeSemigroup.lift θ (idealComplIncl I θ p.1) ∉ I}

lemma idealComplRels_def (I : Set S) (R : Set (FreeSemigroup A × FreeSemigroup A)) (θ : A → S) :
    idealComplRels I R θ = {p | (idealComplIncl I θ p.1, idealComplIncl I θ p.2) ∈ R ∧
      FreeSemigroup.lift θ (idealComplIncl I θ p.1) ∉ I} := rfl

section IdealComplRestriction
variable {I : Set S} {R : Set (FreeSemigroup A × FreeSemigroup A)} {θ : A → S}
@[simp, grind =] theorem mem_idealComplRels_iff
    {p : FreeSemigroup {a : A // θ a ∉ I} × FreeSemigroup {a : A // θ a ∉ I}} :
    p ∈ idealComplRels I R θ ↔ (idealComplIncl I θ p.1, idealComplIncl I θ p.2) ∈ R ∧
      FreeSemigroup.lift θ (idealComplIncl I θ p.1) ∉ I := Iff.rfl

/-- If `x * y` lies outside a two-sided ideal `I`, then `x ∉ I`. -/
theorem IsTwoSidedIdeal.notMem_left_of_mul_notMem (hI : IsTwoSidedIdeal I) {x y : S}
    (hxy : x * y ∉ I) : x ∉ I := fun hx ↦ hxy (hI.mul_right hx y)

/-- If `x * y` lies outside a two-sided ideal `I`, then `y ∉ I`. -/
theorem IsTwoSidedIdeal.notMem_right_of_mul_notMem (hI : IsTwoSidedIdeal I) {x y : S}
    (hxy : x * y ∉ I) : y ∉ I := fun hy ↦ hxy (hI.mul_left x hy)

/-- Canonical lift of `u : FreeSemigroup A` with `FreeSemigroup.lift θ u ∉ I` into
`FreeSemigroup {a : A // θ a ∉ I}` when `I` is a two-sided ideal. -/
def IsTwoSidedIdeal.toIdealComplWord (hI : IsTwoSidedIdeal I) (θ : A → S) :
    (u : FreeSemigroup A) → FreeSemigroup.lift θ u ∉ I → FreeSemigroup {a : A // θ a ∉ I}
  | ⟨a, []⟩, ha => FreeSemigroup.of ⟨a, ha⟩
  | ⟨a, b :: tl⟩, hab =>
    have hmul : θ a * FreeSemigroup.lift θ ⟨b, tl⟩ ∉ I := by
      rwa [show (⟨a, b :: tl⟩ : FreeSemigroup A) = FreeSemigroup.of a * ⟨b, tl⟩ from rfl,
        map_mul (FreeSemigroup.lift θ), FreeSemigroup.lift_of] at hab
    FreeSemigroup.of ⟨a, hI.notMem_left_of_mul_notMem hmul⟩ *
      hI.toIdealComplWord θ ⟨b, tl⟩ (hI.notMem_right_of_mul_notMem hmul)
termination_by u => u.tail.length

@[simp, grind =] theorem IsTwoSidedIdeal.idealComplIncl_toIdealComplWord (hI : IsTwoSidedIdeal I)
    (θ : A → S) (u : FreeSemigroup A) (hu : FreeSemigroup.lift θ u ∉ I) :
    idealComplIncl I θ (hI.toIdealComplWord θ u hu) = u := by
  rcases u with ⟨hd, tl⟩; induction tl generalizing hd with
  | nil => rw [toIdealComplWord]; rfl
  | cons b tl ih => rw [toIdealComplWord, map_mul, idealComplIncl_of, ih]; rfl

@[simp, grind =] theorem IsTwoSidedIdeal.toIdealComplWord_idealComplIncl (hI : IsTwoSidedIdeal I)
    (θ : A → S) (u' : FreeSemigroup {a : A // θ a ∉ I})
    (hu : FreeSemigroup.lift θ (idealComplIncl I θ u') ∉ I) :
    hI.toIdealComplWord θ (idealComplIncl I θ u') hu = u' :=
  idealComplIncl_injective I θ (hI.idealComplIncl_toIdealComplWord θ _ hu)

/-- Lifting words outside a two-sided ideal `I` via `toIdealComplWord` respects word products. -/
theorem IsTwoSidedIdeal.toIdealComplWord_mul (hI : IsTwoSidedIdeal I) (θ : A → S)
    (u v : FreeSemigroup A) (huv : FreeSemigroup.lift θ (u * v) ∉ I) :
    hI.toIdealComplWord θ (u * v) huv =
      hI.toIdealComplWord θ u
        (fun hx ↦ huv (by rw [map_mul (FreeSemigroup.lift θ)]; exact hI.mul_right hx _)) *
      hI.toIdealComplWord θ v
        (fun hy ↦ huv (by rw [map_mul (FreeSemigroup.lift θ)]; exact hI.mul_left _ hy)) :=
  idealComplIncl_injective I θ <| by
    rw [hI.idealComplIncl_toIdealComplWord, map_mul, hI.idealComplIncl_toIdealComplWord,
      hI.idealComplIncl_toIdealComplWord]

/-- Unique lifting of `u : FreeSemigroup A` evaluating outside `I` to `{a : A // θ a ∉ I}`. -/
theorem IsTwoSidedIdeal.existsUnique_idealComplIncl_of_lift_notMem (hI : IsTwoSidedIdeal I)
    {u : FreeSemigroup A} (hu : FreeSemigroup.lift θ u ∉ I) :
    ∃! u' : FreeSemigroup {a : A // θ a ∉ I}, idealComplIncl I θ u' = u :=
  ⟨hI.toIdealComplWord θ u hu, hI.idealComplIncl_toIdealComplWord θ u hu,
    fun _ hu' ↦ idealComplIncl_injective I θ
      (hu'.trans (hI.idealComplIncl_toIdealComplWord θ u hu).symm)⟩

/-- Exact correspondence between `idealComplRels I R θ` and `{(u₀, v₀) ∈ R : u₀θ = v₀θ ∈ S \ I}`. -/
theorem IsDefinedByPresentation.mem_and_lift_notMem_iff_idealComplRels
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I) {u₀ v₀ : FreeSemigroup A} :
    ((u₀, v₀) ∈ R ∧ FreeSemigroup.lift θ u₀ ∉ I) ↔ ∃ p ∈ idealComplRels I R θ,
      idealComplIncl I θ p.1 = u₀ ∧ idealComplIncl I θ p.2 = v₀ := by
  refine ⟨fun ⟨hmem, hu₀⟩ ↦ ?_, fun ⟨_, hp, hu₀, hv₀⟩ ↦ ⟨hu₀ ▸ hv₀ ▸ hp.1, hu₀ ▸ hp.2⟩⟩
  have hv₀ : FreeSemigroup.lift θ v₀ ∉ I := hS.lift_eq_of_mem hmem ▸ hu₀
  exact ⟨(hI.toIdealComplWord θ u₀ hu₀, hI.toIdealComplWord θ v₀ hv₀),
    by rw [mem_idealComplRels_iff, hI.idealComplIncl_toIdealComplWord,
         hI.idealComplIncl_toIdealComplWord]; exact ⟨hmem, hu₀⟩,
    hI.idealComplIncl_toIdealComplWord θ u₀ hu₀, hI.idealComplIncl_toIdealComplWord θ v₀ hv₀⟩

private lemma elemStep_compl (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I)
    {r s : FreeSemigroup A} (hrs : SemigroupPresentation.SymmMem R r s)
    (hr : FreeSemigroup.lift θ r ∉ I) :
    SemigroupPresentation.IsElementaryStep (idealComplRels I R θ) (hI.toIdealComplWord θ r hr)
      (hI.toIdealComplWord θ s (hS.lift_eq_iff.mpr hrs.con ▸ hr)) := by
  set hs : FreeSemigroup.lift θ s ∉ I := hS.lift_eq_iff.mpr hrs.con ▸ hr
  refine SemigroupPresentation.IsElementaryStep.of_symmMem ?_
  rcases hrs with hmem | hmem
  · exact Or.inl ⟨by
      rw [hI.idealComplIncl_toIdealComplWord, hI.idealComplIncl_toIdealComplWord]; exact hmem,
      by rw [hI.idealComplIncl_toIdealComplWord]; exact hr⟩
  · exact Or.inr ⟨by
      rw [hI.idealComplIncl_toIdealComplWord, hI.idealComplIncl_toIdealComplWord]; exact hmem,
      by rw [hI.idealComplIncl_toIdealComplWord]; exact hs⟩

private lemma isElementaryStep_toIdealComplWord (hS : IsDefinedByPresentation S R θ)
    (hI : IsTwoSidedIdeal I) {u v : FreeSemigroup A}
    (hstep : SemigroupPresentation.IsElementaryStep R u v) (hu : FreeSemigroup.lift θ u ∉ I) :
    SemigroupPresentation.IsElementaryStep (idealComplRels I R θ) (hI.toIdealComplWord θ u hu)
      (hI.toIdealComplWord θ v (hS.lift_eq_iff.mpr hstep.con ▸ hu)) := by
  set hv : FreeSemigroup.lift θ v ∉ I := hS.lift_eq_iff.mpr hstep.con ▸ hu
  rcases SemigroupPresentation.isElementaryStep_iff_cases.mp hstep with
    ⟨r, s, hrs, ⟨rfl, rfl⟩ | ⟨p, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨p, q, rfl, rfl⟩⟩
  · exact elemStep_compl hS hI hrs hu
  · have hm : FreeSemigroup.lift θ p * FreeSemigroup.lift θ r ∉ I := by
      rwa [map_mul (FreeSemigroup.lift θ)] at hu
    rw [hI.toIdealComplWord_mul θ p r hu, hI.toIdealComplWord_mul θ p s hv]
    exact (elemStep_compl hS hI hrs (hI.notMem_right_of_mul_notMem hm)).mul_left
      (hI.toIdealComplWord θ p (hI.notMem_left_of_mul_notMem hm))
  · have hm : FreeSemigroup.lift θ r * FreeSemigroup.lift θ q ∉ I := by
      rwa [map_mul (FreeSemigroup.lift θ)] at hu
    rw [hI.toIdealComplWord_mul θ r q hu, hI.toIdealComplWord_mul θ s q hv]
    exact (elemStep_compl hS hI hrs (hI.notMem_left_of_mul_notMem hm)).mul_right
      (hI.toIdealComplWord θ q (hI.notMem_right_of_mul_notMem hm))
  · have hm1 : FreeSemigroup.lift θ (p * r) * FreeSemigroup.lift θ q ∉ I := by
      rwa [map_mul (FreeSemigroup.lift θ)] at hu
    have hpr : FreeSemigroup.lift θ (p * r) ∉ I := hI.notMem_left_of_mul_notMem hm1
    have hm2 : FreeSemigroup.lift θ p * FreeSemigroup.lift θ r ∉ I := by
      rwa [map_mul (FreeSemigroup.lift θ)] at hpr
    rw [hI.toIdealComplWord_mul θ (p * r) q hu, hI.toIdealComplWord_mul θ p r hpr,
      hI.toIdealComplWord_mul θ (p * s) q hv, hI.toIdealComplWord_mul θ p s]
    exact ((elemStep_compl hS hI hrs (hI.notMem_right_of_mul_notMem hm2)).mul_left
      (hI.toIdealComplWord θ p (hI.notMem_left_of_mul_notMem hm2))).mul_right
        (hI.toIdealComplWord θ q (hI.notMem_right_of_mul_notMem hm1))

/-- If `FreeSemigroup.lift θ u = FreeSemigroup.lift θ v ∉ I`, the lifted words in
`FreeSemigroup {a : A // θ a ∉ I}` are congruent modulo `idealComplRels I R θ`. -/
theorem IsDefinedByPresentation.con_toIdealComplWord_of_lift_eq
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I) {u v : FreeSemigroup A}
    (huv : FreeSemigroup.lift θ u = FreeSemigroup.lift θ v) (hu : FreeSemigroup.lift θ u ∉ I) :
    SemigroupPresentation.con (idealComplRels I R θ)
      (hI.toIdealComplWord θ u hu) (hI.toIdealComplWord θ v (huv ▸ hu)) := by
  have hrt : Relation.ReflTransGen (SemigroupPresentation.IsElementaryStep R) u v :=
    SemigroupPresentation.con_iff_reflTransGen_isElementaryStep.mp (hS.lift_eq_iff.mp huv)
  rw [SemigroupPresentation.con_iff_reflTransGen_isElementaryStep]
  induction hrt with
  | refl => exact .refl
  | @tail b c hub hbc ih =>
    have hb_eq : FreeSemigroup.lift θ u = FreeSemigroup.lift θ b :=
      hS.lift_eq_iff.mpr (SemigroupPresentation.con_iff_reflTransGen_isElementaryStep.mpr hub)
    exact (ih hb_eq).tail (isElementaryStep_toIdealComplWord hS hI hbc (hb_eq ▸ hu))

/-- Congruence restriction for words already written over `{a : A // θ a ∉ I}`. -/
theorem IsDefinedByPresentation.con_idealComplRels_of_lift_eq_of_notMem
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I)
    {u' v' : FreeSemigroup {a : A // θ a ∉ I}}
    (huv : FreeSemigroup.lift θ (idealComplIncl I θ u') =
      FreeSemigroup.lift θ (idealComplIncl I θ v'))
    (hu : FreeSemigroup.lift θ (idealComplIncl I θ u') ∉ I) :
    SemigroupPresentation.con (idealComplRels I R θ) u' v' := by
  simpa only [hI.toIdealComplWord_idealComplIncl] using
    hS.con_toIdealComplWord_of_lift_eq hI huv hu

/-- Ideal-complement presentation restriction: for any `u, v : FreeSemigroup A` with
`FreeSemigroup.lift θ u = FreeSemigroup.lift θ v ∉ I`, there exists a unique pair `(u', v')` over
`{a : A // θ a ∉ I}` lifting `(u, v)` and congruent modulo `idealComplRels I R θ`. -/
theorem IsDefinedByPresentation.existsUnique_idealCompl_con
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I) {u v : FreeSemigroup A}
    (huv : FreeSemigroup.lift θ u = FreeSemigroup.lift θ v) (hu : FreeSemigroup.lift θ u ∉ I) :
    ∃! uv : FreeSemigroup {a : A // θ a ∉ I} × FreeSemigroup {a : A // θ a ∉ I},
      idealComplIncl I θ uv.1 = u ∧ idealComplIncl I θ uv.2 = v ∧
        SemigroupPresentation.con (idealComplRels I R θ) uv.1 uv.2 := by
  refine ⟨(hI.toIdealComplWord θ u hu, hI.toIdealComplWord θ v (huv ▸ hu)),
    ⟨hI.idealComplIncl_toIdealComplWord θ u hu, hI.idealComplIncl_toIdealComplWord θ v (huv ▸ hu),
     hS.con_toIdealComplWord_of_lift_eq hI huv hu⟩, ?_⟩
  rintro ⟨u'', v''⟩ ⟨hu'', hv'', -⟩
  exact Prod.ext
    (idealComplIncl_injective I θ (hu''.trans (hI.idealComplIncl_toIdealComplWord θ u hu).symm))
    (idealComplIncl_injective I θ
      (hv''.trans (hI.idealComplIncl_toIdealComplWord θ v (huv ▸ hu)).symm))

/-- Any `ψ : FreeSemigroup {a : A // θ a ∉ I} →ₙ* T` respecting `idealComplRels I R θ` identifies
`u'` and `v'` whenever their `θ`-images agree outside `I`. -/
theorem IsDefinedByPresentation.hom_idealCompl_eq_of_lift_eq
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I)
    {ψ : FreeSemigroup {a : A // θ a ∉ I} →ₙ* T}
    (hψ : ∀ p ∈ idealComplRels I R θ, ψ p.1 = ψ p.2)
    {u' v' : FreeSemigroup {a : A // θ a ∉ I}}
    (huv : FreeSemigroup.lift θ (idealComplIncl I θ u') =
      FreeSemigroup.lift θ (idealComplIncl I θ v'))
    (hu : FreeSemigroup.lift θ (idealComplIncl I θ u') ∉ I) : ψ u' = ψ v' :=
  (Con.conGen_le (c := Con.ker ψ)).mpr (fun a b hab ↦ hψ (a, b) hab)
    (hS.con_idealComplRels_of_lift_eq_of_notMem hI huv hu)

/-- Ideal-complement presentation transfer: if `T` is defined by `idealComplRels I R θ` via `π`,
words `u', v'` over `{a : A // θ a ∉ I}` with equal `θ`-images outside `I` have equal `π`-images. -/
theorem IsDefinedByPresentation.lift_idealCompl_eq_of_isDefinedByPresentation
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I)
    {π : {a : A // θ a ∉ I} → T} (hT : IsDefinedByPresentation T (idealComplRels I R θ) π)
    {u' v' : FreeSemigroup {a : A // θ a ∉ I}}
    (huv : FreeSemigroup.lift θ (idealComplIncl I θ u') =
      FreeSemigroup.lift θ (idealComplIncl I θ v'))
    (hu : FreeSemigroup.lift θ (idealComplIncl I θ u') ∉ I) :
    FreeSemigroup.lift π u' = FreeSemigroup.lift π v' :=
  hT.lift_eq_iff.mpr (hS.con_idealComplRels_of_lift_eq_of_notMem hI huv hu)

/-- If a semigroup `S` is defined by `⟨A | R⟩` via `θ : A → S`, `I` is a two-sided ideal of `S`
with complement `C = Iᶜ`, and `T` is defined by `⟨{a : A // θ a ∉ I} | idealComplRels I R θ⟩` via
`π`, then any words `u, v : FreeSemigroup A` with `FreeSemigroup.lift θ u =
FreeSemigroup.lift θ v ∈ Iᶜ` lift to words `u', v'` over `{a : A // θ a ∉ I}` having equal images
under `FreeSemigroup.lift π`. -/
theorem IsDefinedByPresentation.exists_idealComplIncl_and_lift_eq
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I)
    {π : {a : A // θ a ∉ I} → T} (hT : IsDefinedByPresentation T (idealComplRels I R θ) π)
    {u v : FreeSemigroup A} (huv : FreeSemigroup.lift θ u = FreeSemigroup.lift θ v)
    (hu : FreeSemigroup.lift θ u ∈ Iᶜ) :
    ∃ u' v' : FreeSemigroup {a : A // θ a ∉ I},
      idealComplIncl I θ u' = u ∧ idealComplIncl I θ v' = v ∧
        FreeSemigroup.lift π u' = FreeSemigroup.lift π v' := by
  have hu' : FreeSemigroup.lift θ u ∉ I := hu
  let w₁ := hI.toIdealComplWord θ u hu'
  let w₂ := hI.toIdealComplWord θ v (huv ▸ hu')
  have hw₁ : idealComplIncl I θ w₁ = u := hI.idealComplIncl_toIdealComplWord θ u hu'
  have hw₂ : idealComplIncl I θ w₂ = v := hI.idealComplIncl_toIdealComplWord θ v (huv ▸ hu')
  exact ⟨w₁, w₂, hw₁, hw₂, hS.lift_idealCompl_eq_of_isDefinedByPresentation hI hT
    (by rw [hw₁, hw₂]; exact huv) (by rw [hw₁]; exact hu')⟩

/-- Direct generator-map form of ideal-complement restriction: if `ψ : A → T` respects every
`(u₀, v₀) ∈ R` with `FreeSemigroup.lift θ u₀ ∉ I`, then `FreeSemigroup.lift ψ u =
FreeSemigroup.lift ψ v` whenever `FreeSemigroup.lift θ u = FreeSemigroup.lift θ v ∉ I`. -/
theorem IsDefinedByPresentation.lift_eq_of_lift_eq_of_notMem
    (hS : IsDefinedByPresentation S R θ) (hI : IsTwoSidedIdeal I) {ψ : A → T}
    (hψ : ∀ u₀ v₀, (u₀, v₀) ∈ R → FreeSemigroup.lift θ u₀ ∉ I →
      FreeSemigroup.lift ψ u₀ = FreeSemigroup.lift ψ v₀)
    {u v : FreeSemigroup A} (huv : FreeSemigroup.lift θ u = FreeSemigroup.lift θ v)
    (hu : FreeSemigroup.lift θ u ∉ I) : FreeSemigroup.lift ψ u = FreeSemigroup.lift ψ v := by
  let u' := hI.toIdealComplWord θ u hu; let v' := hI.toIdealComplWord θ v (huv ▸ hu)
  have heq : FreeSemigroup.lift (fun a : {a : A // θ a ∉ I} ↦ ψ a.val) u' =
      FreeSemigroup.lift (fun a : {a : A // θ a ∉ I} ↦ ψ a.val) v' :=
    hS.hom_idealCompl_eq_of_lift_eq hI
      (fun p hp ↦ by
        rw [← lift_idealComplIncl, ← lift_idealComplIncl]; exact hψ _ _ hp.1 hp.2)
      (by rw [hI.idealComplIncl_toIdealComplWord, hI.idealComplIncl_toIdealComplWord]; exact huv)
      (by rw [hI.idealComplIncl_toIdealComplWord]; exact hu)
  rw [← lift_idealComplIncl I θ ψ u', ← lift_idealComplIncl I θ ψ v',
    hI.idealComplIncl_toIdealComplWord, hI.idealComplIncl_toIdealComplWord] at heq
  exact heq
end IdealComplRestriction
end IdealComplement

/-! ### 5. Nontrivial Witnesses and Sanity Checks -/

section Witnesses
/-- `FreeSemigroup Bool` is both `[Nontrivial]` and finitely presented. -/
theorem nontrivial_and_isFinitelyPresented_freeSemigroup_bool :
    Nontrivial (FreeSemigroup Bool) ∧ IsFinitelyPresented (FreeSemigroup Bool) :=
  ⟨⟨FreeSemigroup.of true, FreeSemigroup.of false, fun h ↦ by
      have hhead : true = false := congrArg FreeSemigroup.head h; cases hhead⟩,
   isFinitelyPresented_freeSemigroup Bool⟩

/-- Negative benchmark: the empty relation set admits no elementary rewriting steps. -/
theorem not_isElementaryStep_empty {A : Type u} (u v : FreeSemigroup A) :
    ¬ SemigroupPresentation.IsElementaryStep ∅ u v := by
  rintro ⟨_, _, _, _, (h | h), -, -⟩ <;> exact h

/-- Concrete `[Nontrivial]` witness of a finitely presented semigroup with a nonempty relation set:
the two-generator commutative semigroup `PresentedSemigroup {(ab, ba)}` on `Bool`. -/
theorem nontrivial_and_isFinitelyPresented_commBool_witness :
    let R : Set (FreeSemigroup Bool × FreeSemigroup Bool) :=
      {(FreeSemigroup.of true * FreeSemigroup.of false,
        FreeSemigroup.of false * FreeSemigroup.of true)}
    Nontrivial (PresentedSemigroup R) ∧ IsFinitelyPresented (PresentedSemigroup R) := by
  intro R
  refine ⟨⟨PresentedSemigroup.of R true, PresentedSemigroup.of R false, fun h ↦ ?_⟩,
    isFinitelyPresented_presentedSemigroup (Set.finite_singleton _)⟩
  let φ : PresentedSemigroup R →ₙ* Multiplicative (ℕ × ℕ) :=
    PresentedSemigroup.lift
      (fun b ↦ if b then Multiplicative.ofAdd (1, 0) else Multiplicative.ofAdd (0, 1))
      fun u v huv ↦ by rcases Set.mem_singleton_iff.mp huv with ⟨rfl, rfl⟩; simp [← ofAdd_add]
  have hφ : φ (PresentedSemigroup.of R true) = φ (PresentedSemigroup.of R false) := congrArg φ h
  simp only [φ, PresentedSemigroup.lift_of] at hφ
  cases Multiplicative.ofAdd.injective hφ
end Witnesses
end Semigroup
