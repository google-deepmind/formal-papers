module

public import PaperLib.Computability.Realizability.Covers
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# External and Internal Projectivity of Partitioned Assemblies

This module proves that every partitioned assembly embeds as an externally and internally
projective object in the relative realizability category $\mathsf{RT}(A, A')$. Externally, every
morphism from $\iota(P)$ lifts across any cover (`Assembly.IsPartitioned.exists_lift_of_isCover`),
making $\iota(P)$ categorically projective (`Assembly.IsPartitioned.projective_toRTObj`) and
equipping $\mathsf{RT}(A, A')$ with enough projectives (`RTObj.partCoverPresentation`,
`RTObj.instEnoughProjectives`). Internally, for any partitioned assembly `P`, the exponential
object $X^{\iota(P)}$ (`RTObj.expPartitioned`) satisfies the Cartesian-closed currying adjunction
(`RTObj.evalPartitionedHom`, `RTObj.curryPartitionedEquiv`), its functorial action preserves covers
(`RTObj.expPartitionedMap`, `RTObj.isCover_expPartitionedMap`), and parametrized morphisms lift
globally over partitioned contexts (`Assembly.IsPartitioned.exists_prod_lift_of_isCover`) and
locally over arbitrary contexts (`Assembly.IsPartitioned.exists_local_prod_lift_of_isCover`) under
standard Lean axioms.

## Main declarations

- `Realizability.Assembly.IsPartitioned.exists_lift_of_isCover`,
  `Realizability.Assembly.IsPartitioned.projective_toRTObj`,
  `Realizability.RTObj.partCoverPresentation`, `Realizability.RTObj.instEnoughProjectives`:
  external projectivity of partitioned assemblies and enough projectives in $\mathsf{RT}(A, A')$.
- `Realizability.RTObj.expPartitioned`, `Realizability.RTObj.evalPartitionedHom`,
  `Realizability.RTObj.curryPartitionedHom`, `Realizability.RTObj.uncurryPartitionedHom`,
  `Realizability.RTObj.curryPartitionedEquiv`,
  `Realizability.RTObj.curryPartitionedHom_comp_prodMap`: exponential objects $X^{\iota(P)}$ and
  currying equivalence.
- `Realizability.RTObj.expPartitionedMap`, `Realizability.RTObj.isCover_expPartitionedMap`,
  `Realizability.RTObj.comp_uncurryPartitionedHom`,
  `Realizability.Assembly.IsPartitioned.exists_prod_lift_of_isCover`,
  `Realizability.Assembly.IsPartitioned.exists_local_prod_lift_of_isCover`: preservation of covers
  by $(-)^{\iota(P)}$ and internal projectivity.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Realizability

open PartialCombinatoryAlgebra CategoryTheory

universe u v w z v₁

section TermHelpers

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

private lemma mem_eval_app {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp a b) :
    c ∈ (t₁.app t₂).eval env := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma mem_eval_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {env : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp₂ f a b) :
    c ∈ ((t₀.app t₁).app t₂).eval env :=
  let ⟨_, hu, huc⟩ := mem_papp₂_iff.mp hc; mem_eval_app (mem_eval_app hf ha hu) hb huc

private lemma mem_eval_app₃ {n : ℕ} {t₀ t₁ t₂ t₃ : PCATerm A n} {env : Fin n → A}
    {f a b c d : A} (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env)
    (hc : c ∈ t₃.eval env) (hd : d ∈ papp₃ f a b c) :
    d ∈ (((t₀.app t₁).app t₂).app t₃).eval env :=
  let ⟨_, hu, hud⟩ := mem_papp₃_iff.mp hd; mem_eval_app (mem_eval_app₂ hf ha hb hu) hc hud

private lemma mem_eval_pair_term {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) :
    pair a b ∈ ((PCATerm.const pairComb).app t₁ |>.app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some pairComb) ha hb (by simp only [papp₂_pairComb, Part.mem_some_iff])

private lemma mem_eval_capp {n : ℕ} (c : A) {t : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t.eval env) (hb : b ∈ papp c a) : b ∈ ((PCATerm.const c).app t).eval env :=
  mem_eval_app (Part.mem_some c) ha hb

private lemma mem_eval_capp₂ {n : ℕ} (c : A) {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b d : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hd : d ∈ papp₂ c a b) :
    d ∈ (((PCATerm.const c).app t₁).app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some c) ha hb hd

private lemma mem_eval_capp₃ {n : ℕ} (c : A) {t₁ t₂ t₃ : PCATerm A n} {env : Fin n → A}
    {a b e d : A} (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (he : e ∈ t₃.eval env)
    (hd : d ∈ papp₃ c a b e) :
    d ∈ ((((PCATerm.const c).app t₁).app t₂).app t₃).eval env :=
  mem_eval_app₃ (Part.mem_some c) ha hb he hd

private lemma mem_ev₁_0 (x : A) : x ∈ (PCATerm.var (0 : Fin 1)).eval ![x] := Part.mem_some x

private lemma mem_ev₂_0 (x y : A) : x ∈ (PCATerm.var (0 : Fin 2)).eval ![x, y] := Part.mem_some x

private lemma mem_ev₂_1 (x y : A) : y ∈ (PCATerm.var (1 : Fin 2)).eval ![x, y] := Part.mem_some y

private lemma mem_ev₃_0 (x y z : A) : x ∈ (PCATerm.var (0 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some x

private lemma mem_ev₃_1 (x y z : A) : y ∈ (PCATerm.var (1 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some y

private lemma mem_ev₃_2 (x y z : A) : z ∈ (PCATerm.var (2 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some z

private lemma mem_snoc₃_0 (x y z p : A) :
    x ∈ (PCATerm.var (0 : Fin 3).castSucc).eval (Fin.snoc ![x, y, z] p) := by
  rw [PCATerm.eval_var, Fin.snoc_castSucc]; exact Part.mem_some x

private lemma mem_snoc₃_1 (x y z p : A) :
    y ∈ (PCATerm.var (1 : Fin 3).castSucc).eval (Fin.snoc ![x, y, z] p) := by
  rw [PCATerm.eval_var, Fin.snoc_castSucc]; exact Part.mem_some y

private lemma mem_snoc₃_2 (x y z p : A) :
    z ∈ (PCATerm.var (2 : Fin 3).castSucc).eval (Fin.snoc ![x, y, z] p) := by
  rw [PCATerm.eval_var, Fin.snoc_castSucc]; exact Part.mem_some z

private lemma mem_snoc₃_last (x y z p : A) :
    p ∈ (PCATerm.var (Fin.last 3)).eval (Fin.snoc ![x, y, z] p) := by
  rw [PCATerm.eval_var, Fin.snoc_last]; exact Part.mem_some p

private def pairMapComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.app (.const fstComb) (.var 0))))
    (.app (.const g) (.app (.const sndComb) (.var 0))))

private lemma pairMapComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairMapComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, fstComb_mem A', trivial⟩, hg, sndComb_mem A', trivial⟩

private lemma mem_papp_pairMapComb {f g p u v a b : A}
    (hu : u ∈ papp fstComb p) (hv : v ∈ papp sndComb p) (ha : a ∈ papp f u) (hb : b ∈ papp g v) :
    pair a b ∈ papp (pairMapComb f g) p :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 p) hu) ha)
    (mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 p) hv) hb))

private def pairSplitComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.var 0))) (.app (.const g) (.var 0)))

private lemma pairSplitComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairSplitComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, trivial⟩, hg, trivial⟩

private lemma mem_papp_pairSplitComb {f g x a b : A} (ha : a ∈ papp f x) (hb : b ∈ papp g x) :
    pair a b ∈ papp (pairSplitComb f g) x :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (mem_ev₁_0 x) ha)
    (mem_eval_capp _ (mem_ev₁_0 x) hb))

private def sndTransSymmComb (symm tr : A) : A :=
  abst₂ (.app (.app (.const tr) (.app (.const symm) (.app (.const sndComb) (.var 0))))
    (.app (.const sndComb) (.var 1)))

private lemma sndTransSymmComb_mem {symm tr : A} (hs : symm ∈ A') (ht : tr ∈ A') :
    sndTransSymmComb symm tr ∈ A' :=
  abst₂_mem ⟨⟨ht, hs, sndComb_mem A', trivial⟩, sndComb_mem A', trivial⟩

private lemma mem_papp₂_sndTransSymmComb {symm tr u₁ u₂ q₁ q₁' q₂ d : A}
    (hq₁ : q₁ ∈ papp sndComb u₁) (hq₂ : q₂ ∈ papp sndComb u₂)
    (hq₁' : q₁' ∈ papp symm q₁) (hd : d ∈ papp₂ tr q₁' q₂) :
    d ∈ papp₂ (sndTransSymmComb symm tr) u₁ u₂ :=
  mem_papp₂_abst₂ (mem_eval_capp₂ _ (mem_eval_capp _ (mem_eval_capp _ (mem_ev₂_0 u₁ u₂) hq₁) hq₁')
    (mem_eval_capp _ (mem_ev₂_1 u₁ u₂) hq₂) hd)

private def postCompComb (f : A) : A := abst₂ (.app (.const f) (.app (.var 0) (.var 1)))

private def postCompApp (f r : A) : A := abst₂App₁ (.app (.const f) (.app (.var 0) (.var 1))) r

private lemma postCompComb_mem {f : A} (hf : f ∈ A') : postCompComb f ∈ A' :=
  abst₂_mem ⟨hf, trivial, trivial⟩

private lemma mem_papp_postCompComb (f r : A) : postCompApp f r ∈ papp (postCompComb f) r := by
  simp only [postCompComb, postCompApp, papp_abst₂, Part.mem_some_iff]

private lemma mem_papp_postCompApp {f r p u q : A} (hu : u ∈ papp r p) (hq : q ∈ papp f u) :
    q ∈ papp (postCompApp f r) p :=
  mem_papp_abst₂App₁ (mem_eval_capp _ (mem_eval_app (mem_ev₂_0 r p) (mem_ev₂_1 r p) hu) hq)

private lemma exists_mem_papp₃_curried {t : PCATerm A 4} (x y z : A) :
    ∃ r' ∈ papp₃ (abst₃ t.abstractLast) x y z,
      ∀ {p d : A}, d ∈ t.eval (Fin.snoc ![x, y, z] p) → d ∈ papp r' p := by
  have hdom := PCATerm.dom_eval_abstractLast t ![x, y, z]
  obtain ⟨r', hr'⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨r', ?_, fun {p d} hd ↦ ?_⟩
  · rwa [papp₃_abst₃_eq_of_dom hdom]
  · have hm := PCATerm.mem_eval_abstractLast_papp hd
    rwa [Part.eq_some_iff.mpr hr', Part.bind_some] at hm

end TermHelpers

/-! ### External projectivity of partitioned assemblies and enough projectives -/

namespace Assembly.IsPartitioned

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- External projectivity of partitioned assemblies: for any partitioned assembly `P`, any cover
`e : RTHom A' X Y`, and any `g : RTHom A' (P.toRTObj A') Y`, there exists `h` with
`e.comp h = g`. -/
theorem exists_lift_of_isCover {P : Assembly.{u, v} A} (hP : P.IsPartitioned)
    {X : RTObj.{u, w} A'} {Y : RTObj.{u, z} A'}
    {e : RTHom A' X Y} (he : e.IsCover) (g : RTHom A' (P.toRTObj A') Y) :
    ∃ h : RTHom A' (P.toRTObj A') X, e.comp h = g :=
  RTHom.ind₂ (fun E G hE ↦ by
    rw [RTHom.isCover_mk_iff, RTFuncRel.isCover_iff] at hE
    rcases hE with ⟨rCov, hrCov, hCov⟩
    let rLift : A := bCombApp₂ rCov (bCombApp₂ G.strictRightComb G.totalComb)
    have hrLift : rLift ∈ A' :=
      bCombApp₂_mem hrCov (bCombApp₂_mem G.strictRightComb_mem G.totalComb_mem)
    let rX : A := bCombApp₂ E.strictLeftComb rLift
    have hrX : rX ∈ A' := bCombApp₂_mem E.strictLeftComb_mem hrLift
    have step : ∀ a : P.carrier, ∃ y : Y.carrier, ∃ x : X.carrier,
        (∃ v ∈ papp G.totalComb (hP.realizerOf a), v ∈ G.rel a y) ∧
        (∃ u ∈ papp rLift (hP.realizerOf a), u ∈ E.rel x y) := fun a ↦ by
      obtain ⟨y, v, hv, hGv⟩ := G.total (x := a) ⟨rfl, hP.realizes_realizerOf a⟩
      obtain ⟨q, hq, hqy⟩ := G.strict_right hGv
      obtain ⟨x, u, hu, hEu⟩ := hCov y q hqy
      exact ⟨y, x, ⟨v, hv, hGv⟩, ⟨u, mem_papp_bCombApp₂ (mem_papp_bCombApp₂ hv hq) hu, hEu⟩⟩
    let yOf : P.carrier → Y.carrier := fun a ↦ (step a).choose
    let xOf : P.carrier → X.carrier := fun a ↦ (step a).choose_spec.choose
    have hSpec : ∀ a : P.carrier,
        (∃ v ∈ papp G.totalComb (hP.realizerOf a), v ∈ G.rel a (yOf a)) ∧
        (∃ u ∈ papp rLift (hP.realizerOf a), u ∈ E.rel (xOf a) (yOf a)) :=
      fun a ↦ (step a).choose_spec.choose_spec
    let H : RTFuncRel (P.toRTObj A') X :=
      { rel a x := {d : A | (∃ p ∈ papp fstComb d, p = hP.realizerOf a) ∧
          (∃ t ∈ papp sndComb d, t ∈ X.eqRel (xOf a) x)}
        exists_strict_left := ⟨fstComb, fstComb_mem A', fun a _ _ ⟨⟨p, hp, hpeq⟩, _⟩ ↦
          ⟨p, hp, rfl, hpeq ▸ hP.realizes_realizerOf a⟩⟩
        exists_strict_right := ⟨bCombApp₂ X.extentRightComb sndComb,
          bCombApp₂_mem X.extentRightComb_mem (sndComb_mem A'),
          fun _ _ _ ⟨_, ⟨t, ht, htx⟩⟩ ↦
            let ⟨q, hq, hqx⟩ := X.extent_right_of_eqRel htx
            ⟨q, mem_papp_bCombApp₂ ht hq, hqx⟩⟩
        exists_extensional := by
          refine ⟨abst₃ (.app (.app (.const pairComb) (.app (.const fstComb) (.var 2)))
            (.app (.app (.const X.transComb) (.app (.const sndComb) (.var 2))) (.var 1))),
            abst₃_mem ⟨⟨pairComb_mem A', fstComb_mem A', trivial⟩,
              ⟨X.transComb_mem, sndComb_mem A', trivial⟩, trivial⟩,
            fun _ _ _ _ p q d ⟨haa', _⟩ hxx' ⟨⟨r, hr, hreq⟩, ⟨t, ht, htx⟩⟩ ↦ ?_⟩
          subst haa'; obtain ⟨t', ht', ht'x'⟩ := X.trans_eqRel htx hxx'
          exact ⟨pair r t', mem_papp₃_abst₃ (mem_eval_pair_term
            (mem_eval_capp _ (mem_ev₃_2 p q d) hr)
            (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₃_2 p q d) ht) (mem_ev₃_1 p q d) ht')),
            ⟨r, by simp, hreq⟩, ⟨t', by simp, ht'x'⟩⟩
        exists_singleValued := ⟨sndTransSymmComb X.symmComb X.transComb,
          sndTransSymmComb_mem X.symmComb_mem X.transComb_mem,
          fun _ _ _ _ _ ⟨_, ⟨t₁, ht₁, hx₁⟩⟩ ⟨_, ⟨t₂, ht₂, hx₂⟩⟩ ↦ by
            obtain ⟨t₁', ht₁', hx₁'⟩ := X.symm_eqRel hx₁
            obtain ⟨d, hd, hxd⟩ := X.trans_eqRel hx₁' hx₂
            exact ⟨d, mem_papp₂_sndTransSymmComb ht₁ ht₂ ht₁' hd, hxd⟩⟩
        exists_total := ⟨pairSplitComb iComb rX,
          pairSplitComb_mem (iComb_mem A') hrX, fun a p ⟨_, hp⟩ ↦ by
            have hpeq : p = hP.realizerOf a := hP.eq_realizerOf hp
            obtain ⟨u, hu, hEu⟩ := (hSpec a).2
            obtain ⟨t, ht, htx⟩ := E.strict_left hEu
            exact ⟨xOf a, pair p t,
              mem_papp_pairSplitComb (by simp) (hpeq ▸ mem_papp_bCombApp₂ hu ht),
              ⟨p, by simp, hpeq⟩, ⟨t, by simp, htx⟩⟩⟩ }
    refine ⟨RTHom.mk H, ?_⟩
    rw [RTHom.comp_mk, RTHom.mk_eq_mk_iff]; apply RTFuncRel.Entails.symm
    rw [RTFuncRel.entails_iff]
    let tP : PCATerm A 1 := .app (.const G.strictLeftComb) (.var 0)
    let tTz : PCATerm A 1 := .app (.const rX) tP
    have htP : tP.ConstsIn A' := ⟨G.strictLeftComb_mem, trivial⟩
    have htTz : tTz.ConstsIn A' := ⟨hrX, htP⟩
    refine ⟨abst₁ (.app (.app (.const pairComb) (.app (.app (.const pairComb) tP) tTz))
      (.app (.app (.app (.const E.extensionalComb) tTz)
        (.app (.app (.const G.singleValuedComb) (.app (.const G.totalComb) tP)) (.var 0)))
        (.app (.const rLift) tP))),
      abst₁_mem ⟨⟨pairComb_mem A', ⟨pairComb_mem A', htP⟩, htTz⟩,
        ⟨⟨E.extensionalComb_mem, htTz⟩, ⟨G.singleValuedComb_mem, G.totalComb_mem, htP⟩, trivial⟩,
        hrLift, htP⟩,
      fun a y v hv ↦ ?_⟩
    obtain ⟨p, hp, _, hpP⟩ := G.strict_left hv
    have hpeq : p = hP.realizerOf a := hP.eq_realizerOf hpP
    obtain ⟨vz, hvz, hGvz⟩ := (hSpec a).1
    obtain ⟨uz, huz, hEuz⟩ := (hSpec a).2
    obtain ⟨tz, htz, htxz⟩ := E.strict_left hEuz
    obtain ⟨qyy, hqyy, hqyy_mem⟩ := G.singleValued hGvz hv
    obtain ⟨u', hu', hEu'⟩ := E.extensional htxz hqyy_mem hEuz
    have eP := mem_eval_capp _ (mem_ev₁_0 v) hp
    have eTz := mem_eval_capp _ eP (hpeq ▸ mem_papp_bCombApp₂ huz htz)
    refine ⟨pair (pair p tz) u', mem_papp_abst₁ (mem_eval_pair_term
      (mem_eval_pair_term eP eTz)
      (mem_eval_capp₃ _ eTz (mem_eval_capp₂ _ (mem_eval_capp _ eP (hpeq ▸ hvz))
        (mem_ev₁_0 v) hqyy) (mem_eval_capp _ eP (hpeq ▸ huz)) hu')), ?_⟩
    rw [RTFuncRel.mem_rel_comp_iff]
    exact ⟨xOf a, ⟨pair p tz, by simp, ⟨p, by simp, hpeq⟩, ⟨tz, by simp, htxz⟩⟩,
      ⟨u', by simp, hEu'⟩⟩) e g he

/-- In `RTObj.{u, max u v} A'`, the embedding `P.toRTObj A'` of every partitioned assembly
`P : Assembly.{u, max u v} A` is categorically projective (`CategoryTheory.Projective`). -/
theorem projective_toRTObj {P : Assembly.{u, max u v} A} (hP : P.IsPartitioned) :
    Projective (P.toRTObj A') where
  factors f e _ := by
    have he : RTHom.IsCover e := RTHom.isCover_iff_epi.mpr inferInstance
    exact hP.exists_lift_of_isCover he f

end Assembly.IsPartitioned

namespace RTObj

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Canonical projective presentation of `X : RTObj.{u, max u v} A'` by `X.partCoverAsm`. -/
noncomputable def partCoverPresentation (X : RTObj.{u, max u v} A') :
    ProjectivePresentation X where
  p := X.partCoverAsm.toRTObj A'
  projective := X.isPartitioned_partCoverAsm.projective_toRTObj
  f := X.partCoverHom
  epi := X.isCover_partCoverHom.epi

/-- `RTObj.{u, max u v} A'` has enough projectives, witnessed by canonical partitioned assembly
covers. -/
instance instEnoughProjectives (A' : ElementarySubPCA A) :
    EnoughProjectives (RTObj.{u, max u v} A') where
  presentation X := ⟨X.partCoverPresentation⟩

/-! ### Exponentials by partitioned assemblies and internal projectivity -/

section InternalProjectivity

variable {P : Assembly.{u, v} A}

/-- Exponential object $X^{\iota(P)}$ in $\mathsf{RT}(A, A')$ for a partitioned assembly `P`. -/
@[expose] def expPartitioned (hP : P.IsPartitioned) (X : RTObj.{u, w} A') :
    RTObj.{u, max v w} A' where
  carrier := {f : P.carrier → X.carrier //
    ∃ r : A, ∀ a : P.carrier, ∃ q ∈ papp r (hP.realizerOf a), q ∈ X.extent (f a)}
  eqRel f f' := {r : A | ∀ a : P.carrier,
    ∃ q ∈ papp r (hP.realizerOf a), q ∈ X.eqRel (f.val a) (f'.val a)}
  exists_symm := by
    let t : PCATerm A 2 := .app (.const X.symmComb) (.app (.var 0) (.var 1))
    refine ⟨abst₂ t, abst₂_mem ⟨X.symmComb_mem, trivial, trivial⟩, fun _ _ r hr ↦
      ⟨abst₂App₁ t r, by simp, fun a ↦ ?_⟩⟩
    obtain ⟨q, hq, hqf⟩ := hr a; obtain ⟨q', hq', hq'f⟩ := X.symm_eqRel hqf
    exact ⟨q', mem_papp_abst₂App₁ (mem_eval_capp _
      (mem_eval_app (mem_ev₂_0 r _) (mem_ev₂_1 r _) hq) hq'), hq'f⟩
  exists_trans := by
    let t : PCATerm A 3 := .app (.app (.const X.transComb)
      (.app (.var 0) (.var 2))) (.app (.var 1) (.var 2))
    refine ⟨abst₃ t, abst₃_mem ⟨⟨X.transComb_mem, trivial, trivial⟩, trivial, trivial⟩,
      fun _ _ _ r₁ r₂ hr₁ hr₂ ↦ ⟨abst₃App₂ t r₁ r₂, by simp, fun a ↦ ?_⟩⟩
    obtain ⟨q₁, hq₁, hf₁₂⟩ := hr₁ a; obtain ⟨q₂, hq₂, hf₂₃⟩ := hr₂ a
    obtain ⟨q₃, hq₃, hf₁₃⟩ := X.trans_eqRel hf₁₂ hf₂₃
    exact ⟨q₃, mem_papp_abst₃App₂ (mem_eval_capp₂ _
      (mem_eval_app (mem_ev₃_0 r₁ r₂ _) (mem_ev₃_2 r₁ r₂ _) hq₁)
      (mem_eval_app (mem_ev₃_1 r₁ r₂ _) (mem_ev₃_2 r₁ r₂ _) hq₂) hq₃), hf₁₃⟩

@[simp, grind =] lemma mem_eqRel_expPartitioned_iff (hP : P.IsPartitioned) {X : RTObj.{u, w} A'}
    {f f' : (expPartitioned hP X).carrier} {r : A} :
    r ∈ (expPartitioned hP X).eqRel f f' ↔
      ∀ a : P.carrier, ∃ q ∈ papp r (hP.realizerOf a), q ∈ X.eqRel (f.val a) (f'.val a) := Iff.rfl

private def evalPartitionedFuncRel (hP : P.IsPartitioned) (X : RTObj.{u, w} A') :
    RTFuncRel ((expPartitioned hP X).prodObj (P.toRTObj A')) X where
  rel fa x := {d : A |
    (∃ e ∈ papp fstComb d, e ∈ ((expPartitioned hP X).prodObj (P.toRTObj A')).extent fa) ∧
    (∃ q ∈ papp sndComb d, q ∈ X.eqRel (fa.1.val fa.2) x)}
  exists_strict_left := ⟨fstComb, fstComb_mem A', fun _ _ _ ⟨he, _⟩ ↦ he⟩
  exists_strict_right := ⟨bCombApp₂ X.extentRightComb sndComb,
    bCombApp₂_mem X.extentRightComb_mem (sndComb_mem A'),
    fun _ _ _ ⟨_, ⟨q, hq, hqx⟩⟩ ↦
      let ⟨q', hq', hq'x⟩ := X.extent_right_of_eqRel hqx
      ⟨q', mem_papp_bCombApp₂ hq hq', hq'x⟩⟩
  exists_extensional := by
    let EObj := (expPartitioned hP X).prodObj (P.toRTObj A')
    let tQ₀ : PCATerm A 3 := .app (.const X.symmComb)
      (.app (.app (.const fstComb) (.var 0)) (.app (.const sndComb) (.var 0)))
    refine ⟨abst₃ (.app (.app (.const pairComb) (.app (.const EObj.extentRightComb) (.var 0)))
      (.app (.app (.const X.transComb)
        (.app (.app (.const X.transComb) tQ₀) (.app (.const sndComb) (.var 2)))) (.var 1))),
      abst₃_mem ⟨⟨pairComb_mem A', EObj.extentRightComb_mem, trivial⟩,
        ⟨X.transComb_mem, ⟨X.transComb_mem, X.symmComb_mem, ⟨fstComb_mem A', trivial⟩,
          sndComb_mem A', trivial⟩, sndComb_mem A', trivial⟩, trivial⟩,
      fun fa₁ fa₂ _ _ e qx d ⟨⟨rff, hrff, hff⟩, ⟨pa, hpa, haa, hpP⟩⟩ hqx
        ⟨_, ⟨q, hq, hfx⟩⟩ ↦ ?_⟩
    obtain ⟨e', he', he'_mem⟩ := EObj.extent_right_of_eqRel
      ⟨⟨rff, hrff, hff⟩, ⟨pa, hpa, haa, hpP⟩⟩
    rcases fa₁ with ⟨f₁, a₁⟩; rcases fa₂ with ⟨f₂, a₂⟩
    dsimp only at haa hff hpP hfx ⊢; subst haa
    obtain ⟨q₀, hq₀, hq₀_mem⟩ := hff a₁
    have hq₀' : q₀ ∈ papp rff pa := hP.eq_realizerOf hpP ▸ hq₀
    obtain ⟨q₀s, hq₀s, hq₀s_mem⟩ := X.symm_eqRel hq₀_mem
    obtain ⟨m, hm, hm_mem⟩ := X.trans_eqRel hq₀s_mem hfx
    obtain ⟨q', hq', hq'_mem⟩ := X.trans_eqRel hm_mem hqx
    have eQ₀ := mem_eval_capp _ (mem_eval_app
      (mem_eval_capp _ (mem_ev₃_0 e qx d) hrff)
      (mem_eval_capp _ (mem_ev₃_0 e qx d) hpa) hq₀') hq₀s
    exact ⟨pair e' q', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp _ (mem_ev₃_0 e qx d) he')
      (mem_eval_capp₂ _ (mem_eval_capp₂ _ eQ₀ (mem_eval_capp _ (mem_ev₃_2 e qx d) hq) hm)
        (mem_ev₃_1 e qx d) hq')),
      ⟨e', by simp, he'_mem⟩, ⟨q', by simp, hq'_mem⟩⟩
  exists_singleValued := ⟨sndTransSymmComb X.symmComb X.transComb,
    sndTransSymmComb_mem X.symmComb_mem X.transComb_mem,
    fun _ _ _ _ _ ⟨_, ⟨q₁, hq₁, hx₁⟩⟩ ⟨_, ⟨q₂, hq₂, hx₂⟩⟩ ↦ by
      obtain ⟨q₁', hq₁', hx₁'⟩ := X.symm_eqRel hx₁
      obtain ⟨d, hd, hxd⟩ := X.trans_eqRel hx₁' hx₂
      exact ⟨d, mem_papp₂_sndTransSymmComb hq₁ hq₂ hq₁' hd, hxd⟩⟩
  exists_total := by
    refine ⟨abst₁ (.app (.app (.const pairComb) (.var 0))
      (.app (.app (.const fstComb) (.var 0)) (.app (.const sndComb) (.var 0)))),
      abst₁_mem ⟨⟨pairComb_mem A', trivial⟩, ⟨fstComb_mem A', trivial⟩, sndComb_mem A', trivial⟩,
      fun ⟨f, a⟩ e ⟨⟨rf, hrf, hf_ext⟩, ⟨pa, hpa, _, hpP⟩⟩ ↦ ?_⟩
    obtain ⟨q, hq, hq_mem⟩ := hf_ext a
    have hq' : q ∈ papp rf pa := hP.eq_realizerOf hpP ▸ hq
    exact ⟨f.val a, pair e q, mem_papp_abst₁ (mem_eval_pair_term (mem_ev₁_0 e)
      (mem_eval_app (mem_eval_capp _ (mem_ev₁_0 e) hrf)
        (mem_eval_capp _ (mem_ev₁_0 e) hpa) hq')),
      ⟨e, by simp, ⟨rf, hrf, hf_ext⟩, ⟨pa, hpa, rfl, hpP⟩⟩, ⟨q, by simp, hq_mem⟩⟩

/-- Evaluation morphism $\mathrm{ev} : X^{\iota(P)} \times \iota(P) \to X$ in $\mathsf{RT}(A, A')$
for a partitioned assembly `P`. -/
def evalPartitionedHom (hP : P.IsPartitioned) (X : RTObj.{u, w} A') :
    RTHom A' ((expPartitioned hP X).prodObj (P.toRTObj A')) X :=
  RTHom.mk (evalPartitionedFuncRel hP X)

private lemma evalPartitionedHom_def (hP : P.IsPartitioned) (X : RTObj.{u, w} A') :
    evalPartitionedHom hP X = RTHom.mk (evalPartitionedFuncRel hP X) := rfl

private def curryPartitionedFuncRel (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} (G : RTFuncRel (Z.prodObj (P.toRTObj A')) X) :
    RTFuncRel Z (expPartitioned hP X) where
  rel z₀ f := {d : A | (∃ p₀ ∈ papp fstComb d, p₀ ∈ Z.extent z₀) ∧
    (∃ r ∈ papp sndComb d, ∀ a : P.carrier,
      ∃ u ∈ papp r (hP.realizerOf a), u ∈ G.rel (z₀, a) (f.val a))}
  exists_strict_left := ⟨fstComb, fstComb_mem A', fun _ _ _ ⟨hp₀, _⟩ ↦ hp₀⟩
  exists_strict_right := ⟨bCombApp₂ (postCompComb G.strictRightComb) sndComb,
    bCombApp₂_mem (postCompComb_mem G.strictRightComb_mem) (sndComb_mem A'),
    fun _ _ _ ⟨_, ⟨r, hr, hGr⟩⟩ ↦ ⟨postCompApp G.strictRightComb r,
      mem_papp_bCombApp₂ hr (mem_papp_postCompComb _ _), fun a ↦ by
        obtain ⟨u, hu, hGu⟩ := hGr a; obtain ⟨q, hq, hqf⟩ := G.strict_right hGu
        exact ⟨q, mem_papp_postCompApp hu hq, hqf⟩⟩⟩
  exists_extensional := by
    let v₀ : PCATerm A 4 := .var (0 : Fin 3).castSucc
    let v₁ : PCATerm A 4 := .var (1 : Fin 3).castSucc
    let v₂ : PCATerm A 4 := .var (2 : Fin 3).castSucc
    let vp : PCATerm A 4 := .var (Fin.last 3)
    let tInner : PCATerm A 4 := .app (.app (.app (.const G.extensionalComb)
      (.app (.app (.const pairComb) v₀) vp)) (.app v₁ vp))
      (.app (.app (.const sndComb) v₂) vp)
    let cCur : A := abst₃ tInner.abstractLast
    have hcCur : cCur ∈ A' := abst₃_mem (PCATerm.constsIn_abstractLast
      ⟨⟨⟨G.extensionalComb_mem, ⟨pairComb_mem A', trivial⟩, trivial⟩, trivial, trivial⟩,
        ⟨sndComb_mem A', trivial⟩, trivial⟩)
    refine ⟨abst₃ (.app (.app (.const pairComb) (.app (.const Z.extentRightComb) (.var 0)))
      (.app (.app (.app (.const cCur) (.var 0)) (.var 1)) (.var 2))),
      abst₃_mem ⟨⟨pairComb_mem A', Z.extentRightComb_mem, trivial⟩,
        ⟨⟨hcCur, trivial⟩, trivial⟩, trivial⟩,
      fun _ _ _ _ qz qf d hqz hqf ⟨_, ⟨r, hr, hGr⟩⟩ ↦ ?_⟩
    obtain ⟨pz₂, hpz₂, hpz₂_mem⟩ := Z.extent_right_of_eqRel hqz
    obtain ⟨r', hr', hCur⟩ := exists_mem_papp₃_curried (t := tInner) qz qf d
    refine ⟨pair pz₂ r', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp _ (mem_ev₃_0 qz qf d) hpz₂)
      (mem_eval_capp₃ _ (mem_ev₃_0 qz qf d) (mem_ev₃_1 qz qf d) (mem_ev₃_2 qz qf d) hr')),
      ⟨pz₂, by simp, hpz₂_mem⟩, ⟨r', by simp, fun a ↦ ?_⟩⟩
    let pa := hP.realizerOf a
    obtain ⟨qx, hqx, hqx_mem⟩ := hqf a
    obtain ⟨u, hu, hGu⟩ := hGr a
    obtain ⟨u', hu', hGu'⟩ := G.extensional
      (pair_mem_eqRel_prodObj hqz ⟨rfl, hP.realizes_realizerOf a⟩) hqx_mem hGu
    exact ⟨u', hCur (mem_eval_capp₃ _
      (mem_eval_pair_term (mem_snoc₃_0 qz qf d pa) (mem_snoc₃_last qz qf d pa))
      (mem_eval_app (mem_snoc₃_1 qz qf d pa) (mem_snoc₃_last qz qf d pa) hqx)
      (mem_eval_app (mem_eval_capp _ (mem_snoc₃_2 qz qf d pa) hr)
        (mem_snoc₃_last qz qf d pa) hu) hu'), hGu'⟩
  exists_singleValued := by
    let t : PCATerm A 3 := .app (.app (.const G.singleValuedComb)
      (.app (.app (.const sndComb) (.var 0)) (.var 2)))
      (.app (.app (.const sndComb) (.var 1)) (.var 2))
    refine ⟨abst₃ t, abst₃_mem ⟨⟨G.singleValuedComb_mem, ⟨sndComb_mem A', trivial⟩, trivial⟩,
      ⟨sndComb_mem A', trivial⟩, trivial⟩,
      fun _ _ _ d₁ d₂ ⟨_, ⟨r₁, hr₁, hGr₁⟩⟩ ⟨_, ⟨r₂, hr₂, hGr₂⟩⟩ ↦
        ⟨abst₃App₂ t d₁ d₂, by simp, fun a ↦ ?_⟩⟩
    let pa := hP.realizerOf a
    obtain ⟨u₁, hu₁, hGu₁⟩ := hGr₁ a; obtain ⟨u₂, hu₂, hGu₂⟩ := hGr₂ a
    obtain ⟨qx, hqx, hqx_mem⟩ := G.singleValued hGu₁ hGu₂
    exact ⟨qx, mem_papp_abst₃App₂ (mem_eval_capp₂ _
      (mem_eval_app (mem_eval_capp _ (mem_ev₃_0 d₁ d₂ pa) hr₁) (mem_ev₃_2 d₁ d₂ pa) hu₁)
      (mem_eval_app (mem_eval_capp _ (mem_ev₃_1 d₁ d₂ pa) hr₂) (mem_ev₃_2 d₁ d₂ pa) hu₂) hqx),
      hqx_mem⟩
  exists_total := by
    let tCur : PCATerm A 2 := .app (.const G.totalComb)
      (.app (.app (.const pairComb) (.var 0)) (.var 1))
    have htCur : tCur.ConstsIn A' := ⟨G.totalComb_mem, ⟨pairComb_mem A', trivial⟩, trivial⟩
    refine ⟨pairSplitComb iComb (abst₂ tCur),
      pairSplitComb_mem (iComb_mem A') (abst₂_mem htCur), fun z₀ p₀ hp₀ ↦ ?_⟩
    have hChoice : ∀ a : P.carrier, ∃ x : X.carrier,
        ∃ u ∈ papp (abst₂App₁ tCur p₀) (hP.realizerOf a), u ∈ G.rel (z₀, a) x := fun a ↦ by
      obtain ⟨x, u, hu, hGu⟩ :=
        G.total (pair_mem_eqRel_prodObj hp₀ ⟨rfl, hP.realizes_realizerOf a⟩)
      exact ⟨x, u, mem_papp_abst₂App₁ (mem_eval_capp _
        (mem_eval_pair_term (mem_ev₂_0 p₀ _) (mem_ev₂_1 p₀ _)) hu), hGu⟩
    let f₀ : (expPartitioned hP X).carrier := ⟨fun a ↦ (hChoice a).choose,
      ⟨bCombApp₂ G.strictRightComb (abst₂App₁ tCur p₀), fun a ↦ by
        obtain ⟨u, hu, hGu⟩ := (hChoice a).choose_spec
        obtain ⟨q, hq, hqx⟩ := G.strict_right hGu
        exact ⟨q, mem_papp_bCombApp₂ hu hq, hqx⟩⟩⟩
    exact ⟨f₀, pair p₀ (abst₂App₁ tCur p₀), mem_papp_pairSplitComb (by simp) (by simp),
      ⟨p₀, by simp, hp₀⟩, ⟨abst₂App₁ tCur p₀, by simp, fun a ↦ (hChoice a).choose_spec⟩⟩

/-- Curries a morphism $g : Z \times \iota(P) \to X$ to $\widetilde{g} : Z \to X^{\iota(P)}$ for a
partitioned assembly `P`. -/
def curryPartitionedHom (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} (g : RTHom A' (Z.prodObj (P.toRTObj A')) X) :
    RTHom A' Z (expPartitioned hP X) :=
  RTHom.lift (fun G ↦ RTHom.mk (curryPartitionedFuncRel hP G))
    (fun G₁ G₂ h₁₂ ↦ by
      rw [RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff]
      rw [RTFuncRel.entails_iff] at h₁₂
      rcases h₁₂ with ⟨r₁₂, hr₁₂, hG⟩
      refine ⟨pairMapComb iComb (postCompComb r₁₂),
        pairMapComb_mem (iComb_mem A') (postCompComb_mem hr₁₂),
        fun z₀ f d hd ↦ ?_⟩
      rcases hd with ⟨⟨p₀, hp₀, hp₀_mem⟩, ⟨r, hr, hGr⟩⟩
      refine ⟨pair p₀ (postCompApp r₁₂ r),
        mem_papp_pairMapComb hp₀ hr (by simp) (mem_papp_postCompComb _ _),
        ⟨p₀, by simp, hp₀_mem⟩, ⟨postCompApp r₁₂ r, by simp, fun a ↦ ?_⟩⟩
      obtain ⟨u₁, hu₁, hGu₁⟩ := hGr a; obtain ⟨u₂, hu₂, hGu₂⟩ := hG (z₀, a) (f.val a) u₁ hGu₁
      exact ⟨u₂, mem_papp_postCompApp hu₁ hu₂, hGu₂⟩) g

@[simp, grind =] private lemma curryPartitionedHom_mk (hP : P.IsPartitioned)
    {Z : RTObj.{u, z} A'} {X : RTObj.{u, w} A'}
    (G : RTFuncRel (Z.prodObj (P.toRTObj A')) X) :
    curryPartitionedHom hP (RTHom.mk G) = RTHom.mk (curryPartitionedFuncRel hP G) := by
  simp only [curryPartitionedHom, RTHom.lift_mk]

/-- Uncurries a morphism $k : Z \to X^{\iota(P)}$ to
$\mathrm{ev} \circ (k \times \mathrm{id}_{\iota(P)}) : Z \times \iota(P) \to X$. -/
def uncurryPartitionedHom (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} (k : RTHom A' Z (expPartitioned hP X)) :
    RTHom A' (Z.prodObj (P.toRTObj A')) X :=
  (evalPartitionedHom hP X).comp (prodMapRTHom k (RTHom.id (P.toRTObj A')))

lemma uncurryPartitionedHom_def (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} (k : RTHom A' Z (expPartitioned hP X)) :
    uncurryPartitionedHom hP k =
      (evalPartitionedHom hP X).comp (prodMapRTHom k (RTHom.id (P.toRTObj A'))) := by rfl

private def uncurryPartitionedFuncRel (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} (K : RTFuncRel Z (expPartitioned hP X)) :
    RTFuncRel (Z.prodObj (P.toRTObj A')) X :=
  (evalPartitionedFuncRel hP X).comp (prodLiftFuncRel
    (K.comp (fstFuncRel Z (P.toRTObj A'))) (sndFuncRel Z (P.toRTObj A')))

private lemma mk_uncurryPartitionedFuncRel (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} (K : RTFuncRel Z (expPartitioned hP X)) :
    RTHom.mk (uncurryPartitionedFuncRel hP K) = uncurryPartitionedHom hP (RTHom.mk K) := by
  rw [uncurryPartitionedHom_def, prodMapRTHom_def, RTHom.id_comp, fstRTHom_def, sndRTHom_def,
    RTHom.comp_mk, prodLiftRTHom_mk, evalPartitionedHom_def, RTHom.comp_mk]
  rfl

private def uncurryWitnessTerm (p₀Term dTerm pTerm : PCATerm A 2) : PCATerm A 2 :=
  .app (.app (.const pairComb) (.app (.app (.const pairComb) p₀Term) pTerm)) dTerm

private lemma mem_eval_uncurryWitness {hP : P.IsPartitioned} {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} {K : RTFuncRel Z (expPartitioned hP X)}
    {tL tEv : PCATerm A 2} {env : Fin 2 → A}
    {z₀ : Z.carrier} {a : P.carrier} {f : (expPartitioned hP X).carrier} {x : X.carrier}
    {p₀ pa d rf q : A} (hp₀ : p₀ ∈ Z.extent z₀) (hpa : pa = hP.realizerOf a)
    (hd : d ∈ K.rel z₀ f) (hf_ext : ∀ b, ∃ q ∈ papp rf (hP.realizerOf b), q ∈ X.extent (f.val b))
    (hqx : q ∈ X.eqRel (f.val a) x)
    (eL : pair (pair (pair p₀ pa) d) (pair p₀ pa) ∈ tL.eval env)
    (eEv : pair (pair rf pa) q ∈ tEv.eval env) :
    pair (pair (pair (pair p₀ pa) d) (pair p₀ pa)) (pair (pair rf pa) q) ∈
      (((PCATerm.const pairComb).app tL).app tEv).eval env ∧
    pair (pair (pair (pair p₀ pa) d) (pair p₀ pa)) (pair (pair rf pa) q) ∈
      (uncurryPartitionedFuncRel hP K).rel (z₀, a) x := by
  refine ⟨mem_eval_pair_term eL eEv, ?_⟩
  have hPa : P.Realizes pa a := hpa ▸ hP.realizes_realizerOf a
  exact RTFuncRel.mem_rel_comp_iff.mpr ⟨(f, a),
    ⟨pair (pair (pair p₀ pa) d) (pair p₀ pa), by simp, mem_rel_prodLiftFuncRel_iff.mpr
      ⟨⟨pair (pair p₀ pa) d, by simp, RTFuncRel.mem_rel_comp_iff.mpr
        ⟨z₀, ⟨pair p₀ pa, by simp, mem_rel_fstFuncRel_iff.mpr ⟨⟨p₀, by simp, hp₀⟩,
          ⟨pa, by simp, rfl, hPa⟩⟩⟩, ⟨d, by simp, hd⟩⟩⟩,
       ⟨pair p₀ pa, by simp, mem_rel_sndFuncRel_iff.mpr
         ⟨⟨p₀, by simp, hp₀⟩, ⟨pa, by simp, rfl, hPa⟩⟩⟩⟩⟩,
    ⟨pair (pair rf pa) q, by simp,
      ⟨pair rf pa, by simp, ⟨rf, by simp, hf_ext⟩, ⟨pa, by simp, rfl, hPa⟩⟩,
      ⟨q, by simp, hqx⟩⟩⟩

@[simp] theorem uncurryPartitionedHom_curryPartitionedHom (hP : P.IsPartitioned)
    {Z : RTObj.{u, z} A'} {X : RTObj.{u, w} A'}
    (g : RTHom A' (Z.prodObj (P.toRTObj A')) X) :
    uncurryPartitionedHom hP (curryPartitionedHom hP g) = g :=
  RTHom.ind (fun G ↦ by
    rw [curryPartitionedHom_mk, ← mk_uncurryPartitionedFuncRel, RTHom.mk_eq_mk_iff,
      RTFuncRel.entails_iff]
    let tL : PCATerm A 1 := .app (.const fstComb) (.var 0)
    let tW₁ : PCATerm A 1 := .app (.const fstComb) tL
    let tQz' : PCATerm A 1 :=
      .app (.const Z.symmComb) (.app (.const fstComb) (.app (.const fstComb) tW₁))
    let tCur : PCATerm A 1 := .app (.const sndComb) tW₁
    let tPa : PCATerm A 1 := .app (.const sndComb) (.app (.const sndComb) tL)
    have htL : tL.ConstsIn A' := ⟨fstComb_mem A', trivial⟩
    have htW₁ : tW₁.ConstsIn A' := ⟨fstComb_mem A', htL⟩
    have htQz' : tQz'.ConstsIn A' := ⟨Z.symmComb_mem, fstComb_mem A', fstComb_mem A', htW₁⟩
    have htCur : tCur.ConstsIn A' := ⟨sndComb_mem A', htW₁⟩
    have htPa : tPa.ConstsIn A' := ⟨sndComb_mem A', sndComb_mem A', htL⟩
    refine ⟨abst₁ (.app (.app (.app (.const G.extensionalComb)
      (.app (.app (.const pairComb) tQz') tPa))
      (.app (.const sndComb) (.app (.const sndComb) (.var 0))))
      (.app (.app (.const sndComb) tCur) tPa)),
      abst₁_mem ⟨⟨⟨G.extensionalComb_mem, ⟨pairComb_mem A', htQz'⟩, htPa⟩,
        sndComb_mem A', sndComb_mem A', trivial⟩, ⟨sndComb_mem A', htCur⟩, htPa⟩,
      fun ⟨z₀, a⟩ _ d hd ↦ ?_⟩
    rcases RTFuncRel.mem_rel_comp_iff.mp hd with ⟨⟨f, a'⟩, ⟨sL, hsL, hsL_mem⟩,
      ⟨sEv, hsEv, _, ⟨qx, hqx, hqx_mem⟩⟩⟩
    rcases mem_rel_prodLiftFuncRel_iff.mp hsL_mem with ⟨⟨w₁, hw₁, hw₁_mem⟩, ⟨w₂, hw₂, hw₂_mem⟩⟩
    rcases RTFuncRel.mem_rel_comp_iff.mp hw₁_mem with
      ⟨z₁, ⟨wFst, hwFst, hFst_mem⟩, ⟨dCur, hdCur, _, ⟨r, hr, hGr⟩⟩⟩
    rcases mem_rel_fstFuncRel_iff.mp hFst_mem with ⟨⟨qz, hqz, hqz_mem⟩, _⟩
    obtain ⟨qz', hqz', hqz'_mem⟩ := Z.symm_eqRel hqz_mem
    rcases mem_rel_sndFuncRel_iff.mp hw₂_mem with ⟨_, ⟨pa, hpa, haa', hpP⟩⟩
    dsimp only at haa' hpP hqx_mem; subst haa'
    obtain ⟨u, hu, hGu⟩ := hGr a
    have hu₁ : u ∈ papp r pa := hP.eq_realizerOf hpP ▸ hu
    obtain ⟨u', hu', hGu'⟩ := G.extensional
      (pair_mem_eqRel_prodObj hqz'_mem ⟨rfl, hpP⟩) hqx_mem hGu
    have eL := mem_eval_capp _ (mem_ev₁_0 d) hsL
    have eW₁ := mem_eval_capp _ eL hw₁
    have eQz' := mem_eval_capp _ (mem_eval_capp _ (mem_eval_capp _ eW₁ hwFst) hqz) hqz'
    have eCur := mem_eval_capp _ eW₁ hdCur
    have ePa := mem_eval_capp _ (mem_eval_capp _ eL hw₂) hpa
    exact ⟨u', mem_papp_abst₁ (mem_eval_capp₃ _
      (mem_eval_pair_term eQz' ePa)
      (mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 d) hsEv) hqx)
      (mem_eval_app (mem_eval_capp _ eCur hr) ePa hu₁) hu'), hGu'⟩) g

@[simp] theorem curryPartitionedHom_uncurryPartitionedHom (hP : P.IsPartitioned)
    {Z : RTObj.{u, z} A'} {X : RTObj.{u, w} A'}
    (k : RTHom A' Z (expPartitioned hP X)) :
    curryPartitionedHom hP (uncurryPartitionedHom hP k) = k :=
  RTHom.ind (fun K ↦ by
    rw [← mk_uncurryPartitionedFuncRel, curryPartitionedHom_mk, RTHom.mk_eq_mk_iff]
    apply RTFuncRel.Entails.symm; rw [RTFuncRel.entails_iff]
    let v₀ : PCATerm A 2 := .var 0
    let vp : PCATerm A 2 := .var 1
    let tP₀ : PCATerm A 2 := .app (.const K.strictLeftComb) v₀
    let tW₂ : PCATerm A 2 := .app (.app (.const pairComb) tP₀) vp
    let tL : PCATerm A 2 := .app (.app (.const pairComb) (uncurryWitnessTerm tP₀ v₀ vp)) tW₂
    let tRf : PCATerm A 2 := .app (.const K.strictRightComb) v₀
    let tEv : PCATerm A 2 := .app (.app (.const pairComb)
      (.app (.app (.const pairComb) tRf) vp)) (.app tRf vp)
    let tSnd : PCATerm A 2 := .app (.app (.const pairComb) tL) tEv
    have htP₀ : tP₀.ConstsIn A' := ⟨K.strictLeftComb_mem, trivial⟩
    have htW₂ : tW₂.ConstsIn A' := ⟨⟨pairComb_mem A', htP₀⟩, trivial⟩
    have htEv : tEv.ConstsIn A' := ⟨⟨pairComb_mem A', ⟨pairComb_mem A',
      K.strictRightComb_mem, trivial⟩, trivial⟩, ⟨K.strictRightComb_mem, trivial⟩, trivial⟩
    refine ⟨pairSplitComb K.strictLeftComb (abst₂ tSnd),
      pairSplitComb_mem K.strictLeftComb_mem
        (abst₂_mem ⟨⟨pairComb_mem A', ⟨pairComb_mem A', ⟨pairComb_mem A',
          ⟨pairComb_mem A', htP₀⟩, trivial⟩, trivial⟩, htW₂⟩, htEv⟩),
      fun z₀ f d hd ↦ ?_⟩
    obtain ⟨p₀, hp₀, hp₀_mem⟩ := K.strict_left hd
    obtain ⟨rf, hrf, hf_ext⟩ := K.strict_right hd
    refine ⟨pair p₀ (abst₂App₁ tSnd d), mem_papp_pairSplitComb hp₀ (by simp),
      ⟨p₀, by simp, hp₀_mem⟩, ⟨abst₂App₁ tSnd d, by simp, fun a ↦ ?_⟩⟩
    let pa := hP.realizerOf a
    obtain ⟨q, hq, hqf⟩ := hf_ext a
    have env0 := mem_ev₂_0 d pa; have envp := mem_ev₂_1 d pa
    have eP₀ := mem_eval_capp _ env0 hp₀; have eRf := mem_eval_capp _ env0 hrf
    have eW₂ := mem_eval_pair_term eP₀ envp
    obtain ⟨hev, hrel⟩ := mem_eval_uncurryWitness hp₀_mem rfl hd hf_ext hqf
      (mem_eval_pair_term (mem_eval_pair_term eW₂ env0) eW₂)
      (mem_eval_pair_term (mem_eval_pair_term eRf envp) (mem_eval_app eRf envp hq))
    exact ⟨_, mem_papp_abst₂App₁ hev, hrel⟩) k

/-- Cartesian-closed currying equivalence
$\mathrm{Hom}(Z \times \iota(P), X) \simeq \mathrm{Hom}(Z, X^{\iota(P)})$ in $\mathsf{RT}(A, A')$
for any partitioned assembly `P`. -/
def curryPartitionedEquiv (hP : P.IsPartitioned) (Z : RTObj.{u, z} A') (X : RTObj.{u, w} A') :
    RTHom A' (Z.prodObj (P.toRTObj A')) X ≃ RTHom A' Z (expPartitioned hP X) :=
  ⟨curryPartitionedHom hP, uncurryPartitionedHom hP,
    uncurryPartitionedHom_curryPartitionedHom hP, curryPartitionedHom_uncurryPartitionedHom hP⟩

@[simp, grind =] lemma curryPartitionedEquiv_apply (hP : P.IsPartitioned)
    {Z : RTObj.{u, z} A'} {X : RTObj.{u, w} A'}
    (g : RTHom A' (Z.prodObj (P.toRTObj A')) X) :
    curryPartitionedEquiv hP Z X g = curryPartitionedHom hP g := by rfl

@[simp, grind =] lemma curryPartitionedEquiv_symm_apply (hP : P.IsPartitioned)
    {Z : RTObj.{u, z} A'} {X : RTObj.{u, w} A'}
    (k : RTHom A' Z (expPartitioned hP X)) :
    (curryPartitionedEquiv hP Z X).symm k = uncurryPartitionedHom hP k := by rfl

/-- Naturality of `curryPartitionedHom` in the context object `Z`. -/
theorem curryPartitionedHom_comp_prodMap (hP : P.IsPartitioned) {Z' : RTObj.{u, v₁} A'}
    {Z : RTObj.{u, z} A'} {X : RTObj.{u, w} A'} (α : RTHom A' Z' Z)
    (g : RTHom A' (Z.prodObj (P.toRTObj A')) X) :
    curryPartitionedHom hP (g.comp (prodMapRTHom α (RTHom.id (P.toRTObj A')))) =
      (curryPartitionedHom hP g).comp α := by
  apply (curryPartitionedEquiv hP Z' X).symm.injective
  rw [curryPartitionedEquiv_symm_apply, curryPartitionedEquiv_symm_apply,
    uncurryPartitionedHom_curryPartitionedHom, uncurryPartitionedHom_def]
  conv_rhs => rw [← RTHom.id_comp (RTHom.id (P.toRTObj A')), ← prodMapRTHom_comp,
    ← RTHom.comp_assoc, ← uncurryPartitionedHom_def, uncurryPartitionedHom_curryPartitionedHom]

private def expPartitionedFuncRel (hP : P.IsPartitioned) {X : RTObj.{u, w} A'}
    {Y : RTObj.{u, z} A'} (E : RTFuncRel X Y) :
    RTFuncRel (expPartitioned hP X) (expPartitioned hP Y) where
  rel f g := {r : A | ∀ a : P.carrier,
    ∃ u ∈ papp r (hP.realizerOf a), u ∈ E.rel (f.val a) (g.val a)}
  exists_strict_left := ⟨postCompComb E.strictLeftComb,
    postCompComb_mem E.strictLeftComb_mem,
    fun _ _ r hr ↦ ⟨postCompApp E.strictLeftComb r, mem_papp_postCompComb _ _, fun a ↦ by
      obtain ⟨u, hu, hEu⟩ := hr a; obtain ⟨p, hp, hpx⟩ := E.strict_left hEu
      exact ⟨p, mem_papp_postCompApp hu hp, hpx⟩⟩⟩
  exists_strict_right := ⟨postCompComb E.strictRightComb,
    postCompComb_mem E.strictRightComb_mem,
    fun _ _ r hr ↦ ⟨postCompApp E.strictRightComb r, mem_papp_postCompComb _ _, fun a ↦ by
      obtain ⟨u, hu, hEu⟩ := hr a; obtain ⟨q, hq, hqy⟩ := E.strict_right hEu
      exact ⟨q, mem_papp_postCompApp hu hq, hqy⟩⟩⟩
  exists_extensional := by
    let t : PCATerm A 4 := .app (.app (.app (.const E.extensionalComb)
      (.app (.var (0 : Fin 3).castSucc) (.var (Fin.last 3))))
      (.app (.var (1 : Fin 3).castSucc) (.var (Fin.last 3))))
      (.app (.var (2 : Fin 3).castSucc) (.var (Fin.last 3)))
    refine ⟨abst₃ t.abstractLast, abst₃_mem (PCATerm.constsIn_abstractLast
      ⟨⟨⟨E.extensionalComb_mem, trivial, trivial⟩, trivial, trivial⟩, trivial, trivial⟩),
      fun _ _ _ _ qf qg r hqf hqg hr ↦ ?_⟩
    obtain ⟨r', hr', hCur⟩ := exists_mem_papp₃_curried (t := t) qf qg r
    refine ⟨r', hr', fun a ↦ ?_⟩
    let pa := hP.realizerOf a
    obtain ⟨px, hpx, hpx_mem⟩ := hqf a
    obtain ⟨py, hpy, hpy_mem⟩ := hqg a
    obtain ⟨u, hu, hEu⟩ := hr a
    obtain ⟨u', hu', hEu'⟩ := E.extensional hpx_mem hpy_mem hEu
    exact ⟨u', hCur (mem_eval_capp₃ _
      (mem_eval_app (mem_snoc₃_0 qf qg r pa) (mem_snoc₃_last qf qg r pa) hpx)
      (mem_eval_app (mem_snoc₃_1 qf qg r pa) (mem_snoc₃_last qf qg r pa) hpy)
      (mem_eval_app (mem_snoc₃_2 qf qg r pa) (mem_snoc₃_last qf qg r pa) hu) hu'), hEu'⟩
  exists_singleValued := by
    let t : PCATerm A 3 := .app (.app (.const E.singleValuedComb)
      (.app (.var 0) (.var 2))) (.app (.var 1) (.var 2))
    refine ⟨abst₃ t, abst₃_mem ⟨⟨E.singleValuedComb_mem, trivial, trivial⟩, trivial, trivial⟩,
      fun _ _ _ r₁ r₂ hr₁ hr₂ ↦ ⟨abst₃App₂ t r₁ r₂, by simp, fun a ↦ ?_⟩⟩
    obtain ⟨u₁, hu₁, hEu₁⟩ := hr₁ a; obtain ⟨u₂, hu₂, hEu₂⟩ := hr₂ a
    obtain ⟨q, hq, hqy⟩ := E.singleValued hEu₁ hEu₂
    exact ⟨q, mem_papp_abst₃App₂ (mem_eval_capp₂ _
      (mem_eval_app (mem_ev₃_0 r₁ r₂ _) (mem_ev₃_2 r₁ r₂ _) hu₁)
      (mem_eval_app (mem_ev₃_1 r₁ r₂ _) (mem_ev₃_2 r₁ r₂ _) hu₂) hq), hqy⟩
  exists_total := by
    refine ⟨postCompComb E.totalComb, postCompComb_mem E.totalComb_mem, fun f r hr ↦ ?_⟩
    have hChoice : ∀ a : P.carrier, ∃ y : Y.carrier,
        ∃ u ∈ papp (postCompApp E.totalComb r) (hP.realizerOf a), u ∈ E.rel (f.val a) y :=
            fun a ↦ by
      obtain ⟨q, hq, hqx⟩ := hr a; obtain ⟨y, u, hu, hEu⟩ := E.total hqx
      exact ⟨y, u, mem_papp_postCompApp hq hu, hEu⟩
    let g₀ : (expPartitioned hP Y).carrier := ⟨fun a ↦ (hChoice a).choose,
      ⟨bCombApp₂ E.strictRightComb (postCompApp E.totalComb r), fun a ↦ by
        obtain ⟨u, hu, hEu⟩ := (hChoice a).choose_spec
        obtain ⟨q, hq, hqy⟩ := E.strict_right hEu
        exact ⟨q, mem_papp_bCombApp₂ hu hq, hqy⟩⟩⟩
    exact ⟨g₀, postCompApp E.totalComb r, mem_papp_postCompComb _ _,
      fun a ↦ (hChoice a).choose_spec⟩

/-- Functorial exponential morphism $e^{\iota(P)} : X^{\iota(P)} \to Y^{\iota(P)}$ induced by
`e : RTHom A' X Y` for a partitioned assembly `P`. -/
def expPartitionedMap (hP : P.IsPartitioned) {X : RTObj.{u, w} A'}
    {Y : RTObj.{u, z} A'} (e : RTHom A' X Y) :
    RTHom A' (expPartitioned hP X) (expPartitioned hP Y) :=
  RTHom.lift (fun E ↦ RTHom.mk (expPartitionedFuncRel hP E))
    (fun E₁ E₂ h₁₂ ↦ by
      rw [RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff]
      rw [RTFuncRel.entails_iff] at h₁₂
      rcases h₁₂ with ⟨r₁₂, hr₁₂, hE⟩
      refine ⟨postCompComb r₁₂, postCompComb_mem hr₁₂, fun f g r hr ↦
        ⟨postCompApp r₁₂ r, mem_papp_postCompComb _ _, fun a ↦ ?_⟩⟩
      obtain ⟨u₁, hu₁, hEu₁⟩ := hr a; obtain ⟨u₂, hu₂, hEu₂⟩ := hE (f.val a) (g.val a) u₁ hEu₁
      exact ⟨u₂, mem_papp_postCompApp hu₁ hu₂, hEu₂⟩) e

@[simp, grind =] private lemma expPartitionedMap_mk (hP : P.IsPartitioned)
    {X : RTObj.{u, w} A'} {Y : RTObj.{u, z} A'} (E : RTFuncRel X Y) :
    expPartitionedMap hP (RTHom.mk E) = RTHom.mk (expPartitionedFuncRel hP E) := by
  simp only [expPartitionedMap, RTHom.lift_mk]

/-- Internal projectivity (exponential preservation of covers): for every partitioned assembly `P`
and every cover `e : RTHom A' X Y`, the induced morphism `expPartitionedMap hP e` is a cover. -/
theorem isCover_expPartitionedMap (hP : P.IsPartitioned) {X : RTObj.{u, w} A'}
    {Y : RTObj.{u, z} A'} {e : RTHom A' X Y} (he : e.IsCover) :
    (expPartitionedMap hP e).IsCover :=
  RTHom.ind (fun E hE ↦ by
    rw [RTHom.isCover_mk_iff, RTFuncRel.isCover_iff] at hE
    rw [expPartitionedMap_mk, RTHom.isCover_mk_iff, RTFuncRel.isCover_iff]
    rcases hE with ⟨rCov, hrCov, hCov⟩
    refine ⟨postCompComb rCov, postCompComb_mem hrCov, fun g q hq ↦ ?_⟩
    have hChoice : ∀ a : P.carrier, ∃ x : X.carrier,
        ∃ u ∈ papp (postCompApp rCov q) (hP.realizerOf a), u ∈ E.rel x (g.val a) := fun a ↦ by
      obtain ⟨qy, hqy, hqy_mem⟩ := hq a; obtain ⟨x, u, hu, hEu⟩ := hCov (g.val a) qy hqy_mem
      exact ⟨x, u, mem_papp_postCompApp hqy hu, hEu⟩
    let f₀ : (expPartitioned hP X).carrier := ⟨fun a ↦ (hChoice a).choose,
      ⟨bCombApp₂ E.strictLeftComb (postCompApp rCov q), fun a ↦ by
        obtain ⟨u, hu, hEu⟩ := (hChoice a).choose_spec
        obtain ⟨px, hpx, hpx_mem⟩ := E.strict_left hEu
        exact ⟨px, mem_papp_bCombApp₂ hu hpx, hpx_mem⟩⟩⟩
    exact ⟨f₀, postCompApp rCov q, mem_papp_postCompComb _ _,
      fun a ↦ (hChoice a).choose_spec⟩) e he

/-- Postcomposition commutes with uncurrying:
`e.comp (uncurryPartitionedHom hP k)` equals
`uncurryPartitionedHom hP ((expPartitionedMap hP e).comp k)`. -/
theorem comp_uncurryPartitionedHom (hP : P.IsPartitioned) {Z : RTObj.{u, z} A'}
    {X : RTObj.{u, w} A'} {Y : RTObj.{u, v₁} A'}
    (e : RTHom A' X Y) (k : RTHom A' Z (expPartitioned hP X)) :
    e.comp (uncurryPartitionedHom hP k) =
      uncurryPartitionedHom hP ((expPartitionedMap hP e).comp k) := by
  apply (curryPartitionedEquiv hP Z Y).injective
  rw [curryPartitionedEquiv_apply, curryPartitionedEquiv_apply,
    curryPartitionedHom_uncurryPartitionedHom]
  refine RTHom.ind₂ (fun E K ↦ ?_) e k
  rw [← mk_uncurryPartitionedFuncRel, RTHom.comp_mk, curryPartitionedHom_mk,
    expPartitionedMap_mk, RTHom.comp_mk, RTHom.mk_eq_mk_iff]
  apply RTFuncRel.Entails.symm; rw [RTFuncRel.entails_iff]
  let v₀ : PCATerm A 2 := .var 0
  let vp : PCATerm A 2 := .var 1
  let tD : PCATerm A 2 := .app (.const fstComb) v₀
  let tP₀ : PCATerm A 2 := .app (.const K.strictLeftComb) tD
  let tW₂ : PCATerm A 2 := .app (.app (.const pairComb) tP₀) vp
  let tL : PCATerm A 2 := .app (.app (.const pairComb) (uncurryWitnessTerm tP₀ tD vp)) tW₂
  let tRf : PCATerm A 2 := .app (.const K.strictRightComb) tD
  let tEv : PCATerm A 2 := .app (.app (.const pairComb)
    (.app (.app (.const pairComb) tRf) vp)) (.app tRf vp)
  let tU : PCATerm A 2 := .app (.app (.const pairComb) tL) tEv
  let tSnd : PCATerm A 2 := .app (.app (.const pairComb) tU)
    (.app (.app (.const sndComb) v₀) vp)
  have htD : tD.ConstsIn A' := ⟨fstComb_mem A', trivial⟩
  have htP₀ : tP₀.ConstsIn A' := ⟨K.strictLeftComb_mem, htD⟩
  have htW₂ : tW₂.ConstsIn A' := ⟨⟨pairComb_mem A', htP₀⟩, trivial⟩
  have htL : tL.ConstsIn A' :=
    ⟨⟨pairComb_mem A', ⟨pairComb_mem A', ⟨pairComb_mem A', htP₀⟩, trivial⟩, htD⟩, htW₂⟩
  have htEv : tEv.ConstsIn A' := ⟨⟨pairComb_mem A', ⟨pairComb_mem A',
    K.strictRightComb_mem, htD⟩, trivial⟩, ⟨K.strictRightComb_mem, htD⟩, trivial⟩
  have htU : tU.ConstsIn A' := ⟨⟨pairComb_mem A', htL⟩, htEv⟩
  refine ⟨pairSplitComb (bCombApp₂ K.strictLeftComb fstComb) (abst₂ tSnd),
    pairSplitComb_mem (bCombApp₂_mem K.strictLeftComb_mem (fstComb_mem A'))
      (abst₂_mem ⟨⟨pairComb_mem A', htU⟩, ⟨sndComb_mem A', trivial⟩, trivial⟩),
    fun z₀ g₀ w hw ↦ ?_⟩
  rcases RTFuncRel.mem_rel_comp_iff.mp hw with ⟨f, ⟨d, hd, hKd⟩, ⟨_, hrE, hEr⟩⟩
  obtain ⟨p₀, hp₀, hp₀_mem⟩ := K.strict_left hKd
  obtain ⟨rf, hrf, hf_ext⟩ := K.strict_right hKd
  refine ⟨pair p₀ (abst₂App₁ tSnd w),
    mem_papp_pairSplitComb (mem_papp_bCombApp₂ hd hp₀) (by simp),
    ⟨p₀, by simp, hp₀_mem⟩, ⟨abst₂App₁ tSnd w, by simp, fun a ↦ ?_⟩⟩
  let pa := hP.realizerOf a
  obtain ⟨q, hq, hqf⟩ := hf_ext a
  obtain ⟨uE, huE, hEuE⟩ := hEr a
  have env0 := mem_ev₂_0 w pa; have envp := mem_ev₂_1 w pa
  have eD := mem_eval_capp _ env0 hd
  have eP₀ := mem_eval_capp _ eD hp₀; have eRf := mem_eval_capp _ eD hrf
  have eW₂ := mem_eval_pair_term eP₀ envp
  obtain ⟨hev, hrel⟩ := mem_eval_uncurryWitness hp₀_mem rfl hKd hf_ext hqf
    (mem_eval_pair_term (mem_eval_pair_term eW₂ eD) eW₂)
    (mem_eval_pair_term (mem_eval_pair_term eRf envp) (mem_eval_app eRf envp hq))
  exact ⟨pair _ uE, mem_papp_abst₂App₁ (mem_eval_pair_term hev
    (mem_eval_app (mem_eval_capp _ env0 hrE) envp huE)),
    RTFuncRel.mem_rel_comp_iff.mpr ⟨f.val a, ⟨_, by simp, hrel⟩, ⟨uE, by simp, hEuE⟩⟩⟩

end InternalProjectivity

end RTObj

namespace Assembly.IsPartitioned

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Parametrized cover lifting over partitioned contexts: if `P` and `Q` are partitioned
assemblies and `e : RTHom A' X Y` is a cover, then every `g : RTHom A' (Q × P) Y` lifts to
`h : RTHom A' (Q × P) X` with `e.comp h = g`. -/
theorem exists_prod_lift_of_isCover {P : Assembly.{u, v} A} (hP : P.IsPartitioned)
    {Q : Assembly.{u, z} A} (hQ : Q.IsPartitioned)
    {X : RTObj.{u, w} A'} {Y : RTObj.{u, v₁} A'}
    {e : RTHom A' X Y} (he : e.IsCover)
    (g : RTHom A' ((Q.toRTObj A').prodObj (P.toRTObj A')) Y) :
    ∃ h : RTHom A' ((Q.toRTObj A').prodObj (P.toRTObj A')) X, e.comp h = g := by
  obtain ⟨k, hk⟩ := hQ.exists_lift_of_isCover (RTObj.isCover_expPartitionedMap hP he)
    (RTObj.curryPartitionedHom hP g)
  refine ⟨RTObj.uncurryPartitionedHom hP k, ?_⟩
  rw [RTObj.comp_uncurryPartitionedHom, hk, RTObj.uncurryPartitionedHom_curryPartitionedHom]

/-- Internal projectivity of partitioned assemblies over arbitrary parameter objects `Z`: every
`g : RTHom A' (Z × P) Y` lifts across any cover `e : RTHom A' X Y` after pulling back along the
canonical partitioned cover `Z.partCoverHom × id_P`. -/
theorem exists_local_prod_lift_of_isCover {P : Assembly.{u, v} A} (hP : P.IsPartitioned)
    (Z : RTObj.{u, z} A') {X : RTObj.{u, w} A'} {Y : RTObj.{u, v₁} A'}
    {e : RTHom A' X Y} (he : e.IsCover)
    (g : RTHom A' (Z.prodObj (P.toRTObj A')) Y) :
    ∃ (Q : Assembly.{u, max u z} A), Q.IsPartitioned ∧
      ∃ (c : RTHom A' (Q.toRTObj A') Z)
        (h : RTHom A' ((Q.toRTObj A').prodObj (P.toRTObj A')) X),
        c.IsCover ∧
        e.comp h = g.comp (RTObj.prodMapRTHom c (RTHom.id (P.toRTObj A'))) := by
  refine ⟨Z.partCoverAsm, Z.isPartitioned_partCoverAsm, Z.partCoverHom, ?_⟩
  obtain ⟨h, hh⟩ := hP.exists_prod_lift_of_isCover Z.isPartitioned_partCoverAsm he
    (g.comp (RTObj.prodMapRTHom Z.partCoverHom (RTHom.id (P.toRTObj A'))))
  exact ⟨h, Z.isCover_partCoverHom, hh⟩

end Assembly.IsPartitioned

end Realizability
end
