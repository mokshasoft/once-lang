{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.Core.Meaning where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Denotation.DenotTrace
import qualified MAlonzo.Code.Once.IR.Semantics.Iterative
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Core.Meaning._._∋[_]_
d__'8715''91'_'93'__14 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Core.Meaning._.Blk
d_Blk_34 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Core.Meaning._.Body
d_Body_36 a0 a1 a2 a3 = ()
-- Once.LinCore.Core.Meaning._.Cx
d_Cx_44 a0 a1 = ()
-- Once.LinCore.Core.Meaning._.Defs
d_Defs_46 a0 a1 a2 = ()
-- Once.LinCore.Core.Meaning._.Env
d_Env_48 a0 a1 a2 = ()
-- Once.LinCore.Core.Meaning._.FS
d_FS_50 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> () -> ()
d_FS_50 = erased
-- Once.LinCore.Core.Meaning._.Gd
d_Gd_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> ()
d_Gd_54 = erased
-- Once.LinCore.Core.Meaning._.LF
d_LF_72 a0 a1 = ()
-- Once.LinCore.Core.Meaning._.LTy
d_LTy_78 a0 a1 = ()
-- Once.LinCore.Core.Meaning._.Look
d_Look_82 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.Core.Meaning._.Mg
d_Mg_86 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 -> () -> ()
d_Mg_86 = erased
-- Once.LinCore.Core.Meaning._.Mu
d_Mu_88 a0 a1 a2 = ()
-- Once.LinCore.Core.Meaning._.Sig
d_Sig_104 a0 a1 = ()
-- Once.LinCore.Core.Meaning._.Tm
d_Tm_108 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.Core.Meaning._.lookup
d_lookup_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_lookup_332 ~v0 ~v1 = du_lookup_332
du_lookup_332 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  AgdaAny -> AgdaAny -> AgdaAny
du_lookup_332 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_lookup_2638 v0 v3 v4
-- Once.LinCore.Core.Meaning._.scod
d_scod_408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_408 ~v0 ~v1 = du_scod_408
du_scod_408 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_408 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700
-- Once.LinCore.Core.Meaning._.sdom
d_sdom_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_410 ~v0 ~v1 = du_sdom_410
du_sdom_410 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_410 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.Core.Meaning._.shapeF
d_shapeF_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_shapeF_414 ~v0 ~v1 = du_shapeF_414
du_shapeF_414 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_shapeF_414
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
-- Once.LinCore.Core.Meaning._.⌜_⌝
d_'8988'_'8989'_446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_446 ~v0 ~v1 = du_'8988'_'8989'_446
du_'8988'_'8989'_446 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_446
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Core.Meaning._.⟦_⟧
d_'10214'_'10215'_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_'10214'_'10215'_448 = erased
-- Once.LinCore.Core.Meaning._.⟦_⟧f
d_'10214'_'10215'f_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 -> ()
d_'10214'_'10215'f_450 = erased
-- Once.LinCore.Core.Meaning._.Sig.info
d_info_686 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_686 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Core.Meaning._.Sig.sA
d_sA_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Core.Meaning._.Sig.sB
d_sB_690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_690 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Core.Meaning._.WalkV
d_WalkV_778 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.Core.Meaning.opF
d_opF_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opF_798 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_fromV_654
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v2))
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2))))
      (coe
         MAlonzo.Code.Once.Denotation.DenotTrace.d_sigOpT_108 v0 v1
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v2))
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v2))
         (MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_toV_622
            (MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v2))
            (MAlonzo.Code.Once.SigOp.Info.d_baseA_120
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)))
            v3))
-- Once.LinCore.Core.Meaning.opB
d_opB_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opB_806 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.du_fromF_578
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700 (coe v2)))
      (coe
         d_opF_798 (coe v0) (coe v1) (coe v2)
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v2))
            (coe v3)))
-- Once.LinCore.Core.Meaning.roundL
d_roundL_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  () ->
  () ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_roundL_818 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_roundL_818 v5 v6 v7 v8
du_roundL_818 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_roundL_818 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
             (coe
                v0
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v2)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                       (coe
                          (\ v7 ->
                             coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v7)))
                       (coe
                          v1
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                             (coe v2))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.walkL
d_walkL_846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  () ->
  () ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_walkL_846 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_walkL_846 v5 v6 v7 v8
du_walkL_846 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_walkL_846 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v4
        -> case coe v4 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
               -> coe
                    v0
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v3))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
                           (coe
                              v1
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
                                 (coe v3)))
                           (coe du_walkL_846 (coe v0) (coe v1) (coe v7))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.roundN
d_roundN_870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_roundN_870 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_roundN_870 v4 v5 v6 v7
du_roundN_870 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_roundN_870 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
             (coe
                v0
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v2)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                (coe
                   (\ v5 ->
                      coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5)))
                (coe
                   v1
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.walkN
d_walkN_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_walkN_894 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_walkN_894 v4 v5 v6 v7
du_walkN_894 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_walkN_894 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v4
        -> case coe v4 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
               -> coe
                    v0
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5) (coe v3))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
                    (coe
                       v1
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v3)))
                    (coe du_walkN_894 (coe v0) (coe v1) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.next
d_next_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_next_916 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_next_916 v4 v5
du_next_916 ::
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_next_916 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v2)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2 -> coe v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.walkIterL
d_walkIterL_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  () ->
  () ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_walkIterL_932 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_walkIterL_932 v5 v6 v7
du_walkIterL_932 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_walkIterL_932 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v3
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                    (coe v1 v2)
                    (coe
                       du_next_916
                       (coe
                          MAlonzo.Code.Once.IR.Semantics.Iterative.du_iter'8734'_208
                          (coe v1)))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                           (coe v1 v2)
                           (coe du_next_916 (coe du_walkIterL_932 (coe v6) (coe v1)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.walkIterN
d_walkIterN_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  () ->
  () ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_walkIterN_952 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_walkIterN_952 v4 v5 v6
du_walkIterN_952 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_walkIterN_952 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v3
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                    (coe v1 v2)
                    (coe
                       du_next_916
                       (coe
                          MAlonzo.Code.Once.IR.Semantics.Iterative.du_iter'8734'_208
                          (coe v1)))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                    (coe v1 v2)
                    (coe du_next_916 (coe du_walkIterN_952 (coe v4) (coe v1)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.loopM
d_loopM_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_loopM_978 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10
  = du_loopM_978 v8 v9 v10
du_loopM_978 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.T_WalkV_816 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_loopM_978 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'L_836
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe du_walkIterL_932 (coe v10) (coe v1) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'N_850
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe du_walkIterN_952 (coe v9) (coe v1) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.C_wv'45'no_860
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_iter'8734'_208 (coe v1)
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.Lᶜ
d_L'7580'_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_L'7580'_1016 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v7 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v9)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v11 v14 v15
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
             (coe
                d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5) (coe v11) (coe v15) (coe v8) (coe v9))
             (coe
                d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v11) (coe v6) (coe v14) (coe v8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v15 v16
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v21 v22
                             -> coe
                                  MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                                  (coe
                                     d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                     (coe v17) (coe v19) (coe v15) (coe v8) (coe v21))
                                  (coe
                                     (\ v23 ->
                                        coe
                                          MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                                          (coe
                                             (\ v24 ->
                                                coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                  (coe v23) (coe v24)))
                                          (coe
                                             d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3)
                                             (coe v4) (coe v18) (coe v20) (coe v16) (coe v8)
                                             (coe v22))))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl_874
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
               -> coe
                    seq (coe v13)
                    (coe
                       MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                       (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ρl'8315'_880
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
               -> coe
                    seq (coe v12)
                    (coe
                       MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                       (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc_902
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v16 v17
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v16)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v17) (coe v15)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lassoc'8315'_912
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
               -> case coe v15 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v16 v17
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v16))
                              (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lswap_920
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_dup_926
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linl_940
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_linr_948
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v14 v15
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v16 v17
               -> case coe v9 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v18
                      -> coe
                           d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                           (coe v16) (coe v6) (coe v14) (coe v8) (coe v18)
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                      -> coe
                           d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                           (coe v17) (coe v6) (coe v15) (coe v8) (coe v18)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ldist_974
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
               -> case coe v15 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v16
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v16)))
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v16
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14) (coe v16)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lIn_980
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v12
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh_430 (coe v12)
                          (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lOutμ_986
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v12
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                       (coe v12)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_outμ_266 (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v10 v12 v15 v16 v17
        -> case coe v16 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
               -> coe
                    du_cataC_1022 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                    (coe
                       (\ v18 ->
                          d_L'7580'_1016
                            (coe v0) (coe v1) (coe v2) (coe v3)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v10)
                               (coe v4) (coe v16))
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                               (coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v10)
                                  (coe v16))
                               (coe v6))
                            (coe v6) (coe v17) (coe v8)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                               (coe v10) (coe v18))))
                    (coe v9)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
                      -> coe
                           du_bcataC_1036 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                           (coe
                              (\ v21 v22 ->
                                 d_L'7580'_1016
                                   (coe v0) (coe v1) (coe v2) (coe v3)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v10)
                                      (coe v12)
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v10)
                                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                                      (coe v6))
                                   (coe v6) (coe v17)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                                         (coe v10) (coe v21))
                                      (coe v20))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                         (coe v10))
                                      (coe v22))))
                           (coe v19)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v10 v11 v12 v13 v14 v15 v16 v18
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                (coe v10)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh_430 (coe v10)
                   (coe v9)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v11 v16
        -> case coe v9 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_up_174 (coe v11)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_lookup_2638 v2 v3 v16 v17
                       v18)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v14
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
                             -> coe
                                  MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                                  (coe
                                     (\ v21 ->
                                        coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v19)
                                          (coe v21)))
                                  (coe
                                     d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3)
                                     (coe
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                        (coe v4) (coe v15))
                                     (coe v16) (coe v18) (coe v14)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                        (coe v19))
                                     (coe v20))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v13
        -> coe
             d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5)
             (coe v6) (coe v13) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe v9)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                      -> coe
                           d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v15)
                           (coe v5) (coe v6) (coe v14) (coe v17) (coe v9)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v14
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                      -> coe
                           d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16)
                           (coe v5) (coe v6) (coe v14) (coe v18) (coe v9)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v14 v15
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v16 v17
               -> case coe v8 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v18
                      -> coe
                           d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v16)
                           (coe v5) (coe v6) (coe v14) (coe v18) (coe v9)
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v18
                      -> coe
                           d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v17)
                           (coe v5) (coe v6) (coe v15) (coe v18) (coe v9)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v13
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
               -> coe
                    d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v14)
                       (coe v4))
                    (coe v5) (coe v6) (coe v13)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                       (coe v14)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_outμ_266 (coe v8)))
                    (coe v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v11 v15
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_up_174 (coe v11)
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.du_lookup_2638 v2 v3 v15 v8
                v9)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v15 v16
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       (\ v21 ->
                          coe
                            d_Lg_1056 v0 v1 v2 v3 v18
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                               (coe v19))
                            v20 v15 v16 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v21))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v15 v16
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe d_Lg_1056 v0 v1 v2 v3 v18 v5 v19 v20 v15 v16 v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lev_1144
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v16 v17 v18 v19
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v20 v21
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_up_174 (coe v17)
                                  (coe v20 v21)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bev_1152
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v13 v14 v15 v16
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_up_174 (coe v14)
                    (coe v8 v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v15 v16
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v17 v18 v19 v20
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       (\ v21 ->
                          coe
                            d_Lg_1056 v0 v1 v2 v3 v18
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                            (coe
                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                               (coe v19))
                            v20 v15 v16 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9) (coe v21))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_levω_1176
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v14 v15
               -> case coe v14 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v16 v17 v18 v19
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v20 v21
                             -> coe
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.du_up_174 (coe v17)
                                  (coe v20 v21)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lunf_1184
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v13
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_anaN_286 (coe v0)
                       (coe v13)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_cohc_2006 (coe v13)
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v9)))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lout_1190
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v12
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_emb_132
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                          (coe v12))
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_outν_278 (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v12
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v13
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.d_lit_62 (coe v0) (coe v13)
                       (coe v12))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v10
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_emb_132
             (coe d_opB_806 (coe v0) (coe v1) (coe v10) (coe v9))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v13 v14
        -> coe
             du_loopM_978
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_walkV_874 (coe v5)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v6)
                   (coe v5))
                (coe v13) (coe v14))
             (coe
                d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v5)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 (coe v6)
                   (coe v5))
                (coe v13) (coe v8))
             (coe v9)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.cataC
d_cataC_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_cataC_1022 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_cataC_1022 v0 v1 v2 v3 v4 v6 v7
du_cataC_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_cataC_1022 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v7
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
             (coe
                du_travC_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v4)
                (coe v5) (coe v7))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.travC
d_travC_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_travC_1030 v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_travC_1030 v0 v1 v2 v3 v4 v5 v7 v8
du_travC_1030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_travC_1030 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe
             du_cataC_1022 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v8
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v8
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v10
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
                    (coe
                       du_travC_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                       (coe v6) (coe v10))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v10
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
                    (coe
                       du_travC_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                       (coe v6) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                    (coe
                       du_travC_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                       (coe v6) (coe v10))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                    (coe v13)))
                            (coe
                               du_travC_1030 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                               (coe v6) (coe v11))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.bcataC
d_bcataC_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_bcataC_1036 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_bcataC_1036 v0 v1 v2 v3 v4 v6 v7
du_bcataC_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_bcataC_1036 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v7
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
             (coe
                du_travS_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v4)
                (coe v5) (coe v7))
             (coe v5 v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.travS
d_travS_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
d_travS_1044 v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_travS_1044 v0 v1 v2 v3 v4 v5 v7 v8
du_travS_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Iterative.T_T'8734'_10
du_travS_1044 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe
             du_bcataC_1036 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6) (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v8
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v8
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Iterative.du_return'8734'_22
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v10
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
                    (coe
                       du_travS_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                       (coe v6) (coe v10))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v10
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
                    (coe
                       du_travS_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                       (coe v6) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Iterative.du__'62''62''61''8734'__30
                    (coe
                       du_travS_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                       (coe v6) (coe v10))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Once.IR.Semantics.Iterative.du_fmap'8734'_310
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                    (coe v13)))
                            (coe
                               du_travS_1044 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                               (coe v6) (coe v11))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.Lg
d_Lg_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny
d_Lg_1056 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe
             d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe
             d_L'7580'_1016 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5)
             (coe v6) (coe v7) (coe v8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.Lᴮ
d_L'7470'_1066 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_L'7470'_1066 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v8 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220
        -> coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v10)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234 v17 v18
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v20 v23 v24
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
                    (coe
                       d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v5) (coe v20) (coe v24) (coe v18) (coe v9) (coe v10))
                    (coe
                       d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v20) (coe v6) (coe v23) (coe v17) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250 v18 v19
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v22 v23
                      -> case coe v7 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v29 v30
                             -> case coe v10 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v31 v32
                                    -> coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
                                         (coe
                                            d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe v4) (coe v20) (coe v22) (coe v29) (coe v18)
                                            (coe v9) (coe v31))
                                         (coe
                                            (\ v33 ->
                                               coe
                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                                                 (coe
                                                    (\ v34 ->
                                                       coe
                                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                         (coe v33) (coe v34)))
                                                 (coe
                                                    d_L'7470'_1066 (coe v0) (coe v1) (coe v2)
                                                    (coe v3) (coe v4) (coe v21) (coe v23) (coe v30)
                                                    (coe v19) (coe v9) (coe v32))))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ_1256
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
               -> coe
                    seq (coe v14)
                    (coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v13))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ρ'8315'_1262
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
               -> coe
                    seq (coe v13)
                    (coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'assoc_1284
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
               -> case coe v15 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v17)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v18) (coe v16)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'assoc'8315'_1294
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
               -> case coe v16 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15) (coe v17))
                              (coe v18))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'swap_1302
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15) (coe v14))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dup_1308
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10) (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inl_1322
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'inr_1330
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v10))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'case_1344 v17 v18
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v19 v20
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v25 v26
                      -> case coe v10 of
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v27
                             -> coe
                                  d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v19) (coe v6) (coe v25) (coe v17) (coe v9) (coe v27)
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v27
                             -> coe
                                  d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                  (coe v20) (coe v6) (coe v26) (coe v18) (coe v9) (coe v27)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'dist_1360
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
               -> case coe v16 of
                    MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v17
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15) (coe v17)))
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v17
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15) (coe v17)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'in_1366
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh_430 (coe v13)
                          (coe v10)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'out_1372
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v13
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                       (coe v13)
                       (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_outμ_266 (coe v10)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'cata_1390 v19
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v20 v22 v25 v26 v27
               -> case coe v26 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
                      -> coe
                           du_cataB_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v20)
                           (coe
                              (\ v28 ->
                                 d_L'7470'_1066
                                   (coe v0) (coe v1) (coe v2) (coe v3)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 (coe v20)
                                      (coe v4) (coe v26))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 (coe v20)
                                         (coe v26))
                                      (coe v6))
                                   (coe v6) (coe v27) (coe v19) (coe v9)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                                      (coe v20) (coe v28))))
                           (coe v10)
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v29 v30
                             -> coe
                                  du_bcataB_1086 (coe v0) (coe v1) (coe v2) (coe v3) (coe v20)
                                  (coe
                                     (\ v31 v32 ->
                                        d_L'7470'_1066
                                          (coe v0) (coe v1) (coe v2) (coe v3)
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794
                                             (coe v20) (coe v22)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810
                                                (coe v20)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784))
                                             (coe v6))
                                          (coe v6) (coe v27) (coe v19)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                                                (coe v20) (coe v31))
                                             (coe v30))
                                          (coe
                                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                                             (coe
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                                (coe v20))
                                             (coe v32))))
                                  (coe v29)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'clo_1410
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lclo_1020 v20 v21 v22 v23 v24 v25 v26 v28
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                       (coe v20)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh_430 (coe v20)
                          (coe v10)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'app_1424
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lapp_1034 v18 v23
               -> case coe v10 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v24 v25
                      -> coe
                           MAlonzo.Code.Once.LinCore.Core.Syntax.du_lookup_2638 v2 v3 v23 v24
                           v25
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lend_1436 v16
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v19 v20
                      -> case coe v7 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_lend_1044 v25
                             -> case coe v10 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v26 v27
                                    -> coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                                         (coe
                                            (\ v28 ->
                                               coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                 (coe v26) (coe v28)))
                                         (coe
                                            d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                               (coe v4) (coe v17))
                                            (coe v18) (coe v20) (coe v25) (coe v16)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v9)
                                               (coe v26))
                                            (coe v27))
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446 v15
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v19
               -> coe
                    d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3)
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v5)
                    (coe v6) (coe v19) (coe v15)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'fst_1458 v16
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bfst_1062 v23
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v24 v25
                             -> coe
                                  d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v17)
                                  (coe v5) (coe v6) (coe v23) (coe v16) (coe v24) (coe v10)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470 v16
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v17 v18
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072 v23
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v24 v25
                             -> coe
                                  d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v18)
                                  (coe v5) (coe v6) (coe v23) (coe v16) (coe v25) (coe v10)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'caseE_1484 v17 v18
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v19 v20
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcaseE_1082 v25 v26
                      -> case coe v9 of
                           MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v27
                             -> coe
                                  d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v19)
                                  (coe v5) (coe v6) (coe v25) (coe v17) (coe v27) (coe v10)
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v27
                             -> coe
                                  d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3) (coe v20)
                                  (coe v5) (coe v6) (coe v26) (coe v18) (coe v27) (coe v10)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bout_1494 v15
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v16
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_bout_1090 v20
                      -> coe
                           d_L'7470'_1066 (coe v0) (coe v1) (coe v2) (coe v3)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v16)
                              (coe v4))
                           (coe v5) (coe v6) (coe v20) (coe v15)
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                              (coe v16)
                              (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_outμ_266 (coe v9)))
                           (coe v10)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498
        -> coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v9)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bapp_1510
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_bapp_1106 v17 v21
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_lookup_2638 v2 v3 v21 v9
                    v10
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lam_1526
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v18 v19 v20 v21
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_llam_1120 v27 v28
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              (\ v29 ->
                                 coe
                                   d_Lg_1056 v0 v1 v2 v3 v19
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                                      (coe v20))
                                   v21 v27 v28 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                                      (coe v29))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω_1542
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v18 v19 v20 v21
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω_1134 v27 v28
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe d_Lg_1056 v0 v1 v2 v3 v19 v5 v20 v21 v27 v28 v10)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'ev_1550
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15 -> coe v14 v15
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'bev_1556 -> coe v9 v10
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lamω'7580'_1572
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v18 v19 v20 v21
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_llamω'7580'_1166 v27 v28
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              (\ v29 ->
                                 coe
                                   d_Lg_1056 v0 v1 v2 v3 v19
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v5)
                                      (coe v20))
                                   v21 v27 v28 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                                      (coe v29))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'evω_1580
        -> case coe v10 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15 -> coe v14 v15
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'unf_1588
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v14
               -> coe
                    MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_anaN_286 (coe v0)
                       (coe v14)
                       (coe
                          MAlonzo.Code.Once.LinCore.Core.Syntax.du_cohc_2006 (coe v14)
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v10)))
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v10)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'nout_1594
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194 v13
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.du_coh'8315''185'_484
                       (coe v13))
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_outν_278 (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'const_1602
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v14
               -> case coe v7 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_lconst_1196 v17
                      -> coe
                           MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
                           (coe
                              MAlonzo.Code.Once.LinCore.Core.Syntax.d_lit_62 (coe v0) (coe v14)
                              (coe v17))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'op_1608
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_lop_1202 v13
               -> coe d_opB_806 (coe v0) (coe v1) (coe v13) (coe v10)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v17 v18
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v20 v23 v24
               -> case coe v20 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v25 v26
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v27 v28
                             -> case coe v26 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v29 v30
                                    -> case coe v30 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v31 v32
                                           -> case coe v23 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v37 v38
                                                  -> case coe v37 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v40 v43 v44
                                                         -> case coe v44 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v46 v49 v50
                                                                -> case coe v38 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v52 v55 v56
                                                                       -> case coe v56 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v58 v61 v62
                                                                              -> case coe v61 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v68 v69
                                                                                     -> case coe
                                                                                               v69 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v71 v74 v75
                                                                                            -> case coe
                                                                                                      v10 of
                                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v76 v77
                                                                                                   -> coe
                                                                                                        du_roundL_818
                                                                                                        (coe
                                                                                                           d_L'7470'_1066
                                                                                                           (coe
                                                                                                              v0)
                                                                                                           (coe
                                                                                                              v1)
                                                                                                           (coe
                                                                                                              v2)
                                                                                                           (coe
                                                                                                              v3)
                                                                                                           (coe
                                                                                                              v4)
                                                                                                           (coe
                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                              (coe
                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                              (coe
                                                                                                                 v27))
                                                                                                           (coe
                                                                                                              v40)
                                                                                                           (coe
                                                                                                              v49)
                                                                                                           (coe
                                                                                                              v17)
                                                                                                           (coe
                                                                                                              v9))
                                                                                                        (coe
                                                                                                           d_L'7470'_1066
                                                                                                           (coe
                                                                                                              v0)
                                                                                                           (coe
                                                                                                              v1)
                                                                                                           (coe
                                                                                                              v2)
                                                                                                           (coe
                                                                                                              v3)
                                                                                                           (coe
                                                                                                              v4)
                                                                                                           (coe
                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                              (coe
                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                 (coe
                                                                                                                    v31)
                                                                                                                 (coe
                                                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                              (coe
                                                                                                                 v27))
                                                                                                           (coe
                                                                                                              v27)
                                                                                                           (coe
                                                                                                              v74)
                                                                                                           (coe
                                                                                                              v18)
                                                                                                           (coe
                                                                                                              v9))
                                                                                                        (coe
                                                                                                           v77)
                                                                                                        (coe
                                                                                                           MAlonzo.Code.Once.LinCore.Core.Syntax.d_outμ_266
                                                                                                           (coe
                                                                                                              v76))
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v16 v17
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v19 v22 v23
               -> case coe v19 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v24 v25
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v26 v27
                             -> case coe v22 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v32 v33
                                    -> case coe v32 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v35 v38 v39
                                           -> case coe v39 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v41 v44 v45
                                                  -> case coe v33 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v47 v50 v51
                                                         -> case coe v51 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v53 v56 v57
                                                                -> case coe v56 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v63 v64
                                                                       -> case coe v64 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v66 v69 v70
                                                                              -> case coe v10 of
                                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v71 v72
                                                                                     -> coe
                                                                                          du_roundN_870
                                                                                          (coe
                                                                                             d_L'7470'_1066
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v3)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                (coe
                                                                                                   v26))
                                                                                             (coe
                                                                                                v35)
                                                                                             (coe
                                                                                                v44)
                                                                                             (coe
                                                                                                v16)
                                                                                             (coe
                                                                                                v9))
                                                                                          (coe
                                                                                             d_L'7470'_1066
                                                                                             (coe
                                                                                                v0)
                                                                                             (coe
                                                                                                v1)
                                                                                             (coe
                                                                                                v2)
                                                                                             (coe
                                                                                                v3)
                                                                                             (coe
                                                                                                v4)
                                                                                             (coe
                                                                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                (coe
                                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                (coe
                                                                                                   v26))
                                                                                             (coe
                                                                                                v26)
                                                                                             (coe
                                                                                                v69)
                                                                                             (coe
                                                                                                v17)
                                                                                             (coe
                                                                                                v9))
                                                                                          (coe v72)
                                                                                          (coe
                                                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.d_outμ_266
                                                                                             (coe
                                                                                                v71))
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'walkL_1652
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v22 v23
               -> case coe v22 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v25 v28 v29
                      -> case coe v25 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v30 v31
                             -> case coe v30 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v32 v33
                                    -> case coe v31 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v34 v35
                                           -> case coe v35 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v36 v37
                                                  -> case coe v28 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v42 v43
                                                         -> case coe v42 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v45 v48 v49
                                                                -> case coe v49 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v51 v54 v55
                                                                       -> case coe v43 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v57 v60 v61
                                                                              -> case coe v61 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v63 v66 v67
                                                                                     -> case coe
                                                                                               v66 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v73 v74
                                                                                            -> case coe
                                                                                                      v74 of
                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v76 v79 v80
                                                                                                   -> case coe
                                                                                                             v23 of
                                                                                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundL_1622 v87 v88
                                                                                                          -> case coe
                                                                                                                    v10 of
                                                                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v89 v90
                                                                                                                 -> coe
                                                                                                                      du_walkL_846
                                                                                                                      (coe
                                                                                                                         d_L'7470'_1066
                                                                                                                         (coe
                                                                                                                            v0)
                                                                                                                         (coe
                                                                                                                            v1)
                                                                                                                         (coe
                                                                                                                            v2)
                                                                                                                         (coe
                                                                                                                            v3)
                                                                                                                         (coe
                                                                                                                            v4)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                                            (coe
                                                                                                                               v32))
                                                                                                                         (coe
                                                                                                                            v6)
                                                                                                                         (coe
                                                                                                                            v54)
                                                                                                                         (coe
                                                                                                                            v87)
                                                                                                                         (coe
                                                                                                                            v9))
                                                                                                                      (coe
                                                                                                                         d_L'7470'_1066
                                                                                                                         (coe
                                                                                                                            v0)
                                                                                                                         (coe
                                                                                                                            v1)
                                                                                                                         (coe
                                                                                                                            v2)
                                                                                                                         (coe
                                                                                                                            v3)
                                                                                                                         (coe
                                                                                                                            v4)
                                                                                                                         (coe
                                                                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                            (coe
                                                                                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                                               (coe
                                                                                                                                  v36)
                                                                                                                               (coe
                                                                                                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182))
                                                                                                                            (coe
                                                                                                                               v32))
                                                                                                                         (coe
                                                                                                                            v32)
                                                                                                                         (coe
                                                                                                                            v79)
                                                                                                                         (coe
                                                                                                                            v88)
                                                                                                                         (coe
                                                                                                                            v9))
                                                                                                                      (coe
                                                                                                                         v89)
                                                                                                                      (coe
                                                                                                                         v90)
                                                                                                               _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'walkN_1668
        -> case coe v7 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_liter_1212 v21 v22
               -> case coe v21 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v24 v27 v28
                      -> case coe v24 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v29 v30
                             -> case coe v29 of
                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v31 v32
                                    -> case coe v27 of
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcase_958 v37 v38
                                           -> case coe v37 of
                                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v40 v43 v44
                                                  -> case coe v44 of
                                                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v46 v49 v50
                                                         -> case coe v38 of
                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v52 v55 v56
                                                                -> case coe v56 of
                                                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v58 v61 v62
                                                                       -> case coe v61 of
                                                                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868 v68 v69
                                                                              -> case coe v69 of
                                                                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856 v71 v74 v75
                                                                                     -> case coe
                                                                                               v22 of
                                                                                          MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'roundN_1634 v81 v82
                                                                                            -> case coe
                                                                                                      v10 of
                                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v83 v84
                                                                                                   -> coe
                                                                                                        du_walkN_894
                                                                                                        (coe
                                                                                                           d_L'7470'_1066
                                                                                                           (coe
                                                                                                              v0)
                                                                                                           (coe
                                                                                                              v1)
                                                                                                           (coe
                                                                                                              v2)
                                                                                                           (coe
                                                                                                              v3)
                                                                                                           (coe
                                                                                                              v4)
                                                                                                           (coe
                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                              (coe
                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                              (coe
                                                                                                                 v31))
                                                                                                           (coe
                                                                                                              v6)
                                                                                                           (coe
                                                                                                              v49)
                                                                                                           (coe
                                                                                                              v81)
                                                                                                           (coe
                                                                                                              v9))
                                                                                                        (coe
                                                                                                           d_L'7470'_1066
                                                                                                           (coe
                                                                                                              v0)
                                                                                                           (coe
                                                                                                              v1)
                                                                                                           (coe
                                                                                                              v2)
                                                                                                           (coe
                                                                                                              v3)
                                                                                                           (coe
                                                                                                              v4)
                                                                                                           (coe
                                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                                                                                              (coe
                                                                                                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                                              (coe
                                                                                                                 v31))
                                                                                                           (coe
                                                                                                              v31)
                                                                                                           (coe
                                                                                                              v74)
                                                                                                           (coe
                                                                                                              v82)
                                                                                                           (coe
                                                                                                              v9))
                                                                                                        (coe
                                                                                                           v83)
                                                                                                        (coe
                                                                                                           v84)
                                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                _ -> MAlonzo.RTE.mazUnreachableError
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.cataB
d_cataB_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_cataB_1072 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_cataB_1072 v0 v1 v2 v3 v4 v6 v7
du_cataB_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_cataB_1072 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
             (coe
                du_travB_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v4)
                (coe v5) (coe v7))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.travB
d_travB_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_travB_1080 v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_travB_1080 v0 v1 v2 v3 v4 v5 v7 v8
du_travB_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_travB_1080 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe
             du_cataB_1072 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
             (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v8
        -> coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v8
        -> coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
                    (coe
                       du_travB_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                       (coe v6) (coe v10))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
                    (coe
                       du_travB_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                       (coe v6) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
                    (coe
                       du_travB_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                       (coe v6) (coe v10))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                    (coe v13)))
                            (coe
                               du_travB_1080 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v9)
                               (coe v6) (coe v11))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.bcataB
d_bcataB_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny ->
   AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_bcataB_1086 v0 v1 v2 v3 v4 ~v5 v6 v7
  = du_bcataB_1086 v0 v1 v2 v3 v4 v6 v7
du_bcataB_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny ->
   AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Mu_232 ->
  MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_bcataB_1086 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_inμ_262 v7
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
             (coe
                du_travSB_1094 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v4) (coe v5) (coe v7))
             (coe v5 v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.Sem.travSB
d_travSB_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  () ->
  (AgdaAny ->
   AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_travSB_1094 v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_travSB_1094 v0 v1 v2 v3 v4 v5 v7 v8
du_travSB_1094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  (AgdaAny ->
   AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112) ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_travSB_1094 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
        -> coe
             du_bcataB_1086 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6) (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144 v8
        -> coe MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116 (coe v7)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146 v8
        -> coe
             MAlonzo.Code.Once.IR.Semantics.Trace.C_ret_116
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38)
                    (coe
                       du_travSB_1094 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v8) (coe v6) (coe v10))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v10
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42)
                    (coe
                       du_travSB_1094 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v9) (coe v6) (coe v10))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150 v8 v9
        -> case coe v7 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_bindT_78
                    (coe
                       du_travSB_1094 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                       (coe v8) (coe v6) (coe v10))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.du_fmapT_104
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                    (coe v13)))
                            (coe
                               du_travSB_1094 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                               (coe v9) (coe v6) (coe v11))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.⟦_⟧Bd
d_'10214'_'10215'Bd_2058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_'10214'_'10215'Bd_2058 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_b1_2556 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v14 v15 v16 v17 v18
               -> coe
                    d_Lg_1056 v0 v1 v2 v5 v15
                    (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                    (coe
                       MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v16)
                       (coe v17))
                    v18 v12 v13 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_bω_2568 v12 v13
        -> case coe v3 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728 v14 v15 v16 v17 v18
               -> coe d_Lg_1056 v0 v1 v2 v5 v15 v16 v17 v18 v12 v13 v6 v7
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.⟦_⟧D
d_'10214'_'10215'D_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Env_2622
d_'10214'_'10215'D_2086 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2572
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_ε_2624
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2578 v6 v7
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 v8 v9
               -> coe
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__2630
                    (d_'10214'_'10215'D_2086 (coe v0) (coe v1) (coe v8) (coe v6))
                    (d_'10214'_'10215'Bd_2058
                       (coe v0) (coe v1) (coe v8) (coe v9) (coe v7)
                       (coe d_'10214'_'10215'D_2086 (coe v0) (coe v1) (coe v8) (coe v6)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Core.Meaning.lookup-look
d_lookup'45'look_2112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Body_2542 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Look_2588 ->
  AgdaAny ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lookup'45'look_2112 = erased
