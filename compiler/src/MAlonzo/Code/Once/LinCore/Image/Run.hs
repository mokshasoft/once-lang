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

module MAlonzo.Code.Once.LinCore.Image.Run where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Image.Run._.Coalg
d_Coalg_42 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_Coalg_42 ~v0 ~v1 ~v2 = du_Coalg_42
du_Coalg_42 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_Coalg_42
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_Coalg_1674
-- Once.LinCore.Image.Run._.Defs
d_Defs_48 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.Kd
d_Kd_66 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.LF∙
d_LF'8729'_76 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_76 ~v0 ~v1 ~v2 = du_LF'8729'_76
du_LF'8729'_76 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_76
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Image.Run._.LTm
d_LTm_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_78 = erased
-- Once.LinCore.Image.Run._.LTy
d_LTy_80 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.LoopL
d_LoopL_86 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.Sig
d_Sig_106 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.Tm
d_Tm_110 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Image.Run._.copyPick
d_copyPick_158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LoopL_1794
d_copyPick_158 ~v0 ~v1 ~v2 = du_copyPick_158
du_copyPick_158 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LoopL_1794
du_copyPick_158
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_copyPick_1908
-- Once.LinCore.Image.Run._.scod
d_scod_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_410 ~v0 ~v1 ~v2 = du_scod_410
du_scod_410 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_410 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700
-- Once.LinCore.Image.Run._.sdom
d_sdom_412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_412 ~v0 ~v1 ~v2 = du_sdom_412
du_sdom_412 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_412 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.Image.Run._.toF
d_toF_428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
d_toF_428 ~v0 ~v1 ~v2 = du_toF_428
du_toF_428 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
du_toF_428 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
-- Once.LinCore.Image.Run._.⌜_⌝
d_'8988'_'8989'_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_448 ~v0 ~v1 ~v2 = du_'8988'_'8989'_448
du_'8988'_'8989'_448 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_448
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Image.Run._.Sig.info
d_info_688 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_688 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Image.Run._.Sig.sA
d_sA_690 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_690 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Image.Run._.Sig.sB
d_sB_692 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_692 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Image.Run._.opF
d_opF_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opF_788 v0 v1 ~v2 = du_opF_788 v0 v1
du_opF_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_opF_788 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
-- Once.LinCore.Image.Run._.OpPath
d_OpPath_866 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.Image.Run._.Outcome
d_Outcome_868 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.Run
d_Run_882 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.Image.Run._.Why
d_Why_900 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.er
d_er_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
d_er_1002 v0 v1 ~v2 = du_er_1002 v0 v1
du_er_1002 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
du_er_1002 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
      (coe v1)
-- Once.LinCore.Image.Run._.ios
d_ios_1042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
d_ios_1042 ~v0 ~v1 ~v2 = du_ios_1042
du_ios_1042 ::
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
du_ios_1042
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_ios_3430
-- Once.LinCore.Image.Run._.Ev
d_Ev_1570 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.Lam
d_Lam_1574 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.Image.Run._.MV
d_MV_1576 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.TEv
d_TEv_1586 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.Trace
d_Trace_1594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Trace_1594 = erased
-- Once.LinCore.Image.Run._.copy
d_copy_1600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_copy_1600 ~v0 ~v1 ~v2 = du_copy_1600
du_copy_1600 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_copy_1600
  = coe MAlonzo.Code.Once.LinCore.Core.Values.du_copy_1100
-- Once.LinCore.Image.Run._.once-of
d_once'45'of_1636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922
d_once'45'of_1636 v0 ~v1 ~v2 = du_once'45'of_1636 v0
du_once'45'of_1636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922
du_once'45'of_1636 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Values.du_once'45'of_974 (coe v0)
-- Once.LinCore.Image.Run._.szc
d_szc_1646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_szc_1646 ~v0 ~v1 ~v2 = du_szc_1646
du_szc_1646 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_szc_1646 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_szc_860
-- Once.LinCore.Image.Run._.szν
d_szν_1650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_szν_1650 ~v0 ~v1 ~v2 = du_szν_1650
du_szν_1650 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_szν_1650 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_szν_864
-- Once.LinCore.Image.Run._.Cfg
d_Cfg_1752 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.Sh
d_Sh_1756 a0 a1 a2 = ()
-- Once.LinCore.Image.Run._.Slots
d_Slots_1760 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.Stk
d_Stk_1762 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.fsz
d_fsz_1768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer
d_fsz_1768 ~v0 ~v1 ~v2 = du_fsz_1768
du_fsz_1768 :: Integer
du_fsz_1768
  = coe MAlonzo.Code.Once.LinCore.Image.Configurations.du_fsz_954
-- Once.LinCore.Image.Run._.see
d_see_1772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_see_1772 ~v0 ~v1 ~v2 = du_see_1772
du_see_1772 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_see_1772 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000 v2
-- Once.LinCore.Image.Run._.seeAt
d_seeAt_1774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_seeAt_1774 ~v0 ~v1 ~v2 = du_seeAt_1774
du_seeAt_1774 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_seeAt_1774 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.du_seeAt_1022 v1 v2
      v3
-- Once.LinCore.Image.Run._.tailˢ
d_tail'738'_1776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_tail'738'_1776 ~v0 ~v1 ~v2 = du_tail'738'_1776
du_tail'738'_1776 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
du_tail'738'_1776 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.du_tail'738'_1012 v2
-- Once.LinCore.Image.Run._.Cfg.envs
d_envs_1782 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_envs_1782 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_envs_1040 (coe v0)
-- Once.LinCore.Image.Run._.Cfg.opds
d_opds_1784 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968
d_opds_1784 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_opds_1042 (coe v0)
-- Once.LinCore.Image.Run._.Sh.env
d_env_1788 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_1788 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0)
-- Once.LinCore.Image.Run._.Sh.ops
d_ops_1790 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_1790 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0)
-- Once.LinCore.Image.Run._._⊳_
d__'8883'__1808 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d__'8883'__1808 ~v0 ~v1 ~v2 = du__'8883'__1808
du__'8883'__1808 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
du__'8883'__1808
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.du__'8883'__1044
-- Once.LinCore.Image.Run._.Codeᴵ
d_Code'7477'_1818 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Image.Run._.Insᴵ
d_Ins'7477'_1820 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Image.Run._.Key
d_Key_1824 a0 a1 a2 a3 = ()
-- Once.LinCore.Image.Run._.blockᴵ
d_block'7477'_1840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_block'7477'_1840 v0 ~v1 v2 = du_block'7477'_1840 v0 v2
du_block'7477'_1840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_block'7477'_1840 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.d_block'7477'_2920 (coe v0)
      (coe v1)
-- Once.LinCore.Image.Run._.topv
d_topv_2004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_topv_2004 ~v0 ~v1 ~v2 = du_topv_2004
du_topv_2004 ::
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
du_topv_2004 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.du_topv_1742 v0 v2
-- Once.LinCore.Image.Run._.tr1
d_tr1_2006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
d_tr1_2006 ~v0 ~v1 ~v2 = du_tr1_2006
du_tr1_2006 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
du_tr1_2006 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.du_tr1_1238 v1 v4
-- Once.LinCore.Image.Run._.trω
d_trω_2012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
d_trω_2012 ~v0 ~v1 ~v2 = du_trω_2012
du_trω_2012 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
du_trω_2012 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.du_trω_1254 v0 v1 v2 v4
-- Once.LinCore.Image.Run.Ret
d_Ret_2168 a0 a1 a2 a3 a4 = ()
data T_Ret_2168
  = C_'91''93''691'_2172 |
    C_frm_2186 (Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180)
               [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
               [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
               MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
               MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
               MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
               MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968
               T_Ret_2168 |
    C__'8759''8305'__2194 MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
                          MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
                          T_Ret_2168
-- Once.LinCore.Image.Run.Xchg
d_Xchg_2202 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
data T_Xchg_2202 = C_xg_2216
-- Once.LinCore.Image.Run.Shuffle
d_Shuffle_2222 a0 a1 a2 a3 a4 a5 a6 a7 a8 = ()
data T_Shuffle_2222
  = C_sh'45'unpair_2240 | C_sh'45'pair_2258 | C_sh'45'swap_2276 |
    C_sh'45'unit_2286 | C_sh'45'untag_2306 | C_sh'45'untag'8321'_2322 |
    C_sh'45'tag'8321'_2338 | C_sh'45'elend_2358 |
    C_sh'45'eunlend_2380 | C_sh'45'elift_2390 |
    C_sh'45'efst_2408 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_sh'45'esnd_2426 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_sh'45'epair_2450 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_sh'45'eout_2466 |
    C_sh'45'eoutq_2482 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_sh'45'eapp_2498 | C_sh'45'epop_2512 | C_sh'45'eword_2526 |
    C_sh'45'openω_2550 MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922 |
    C_sh'45'copen_2576 MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 |
    C_sh'45'copenν_2594 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
-- Once.LinCore.Image.Run.StepI
d_StepI_2606 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
             a16
  = ()
data T_StepI_2606
  = C_i'45'shuffle_2630 T_Shuffle_2222 |
    C_i'45'xchg_2662 T_Xchg_2202 |
    C_i'45'prim_2698 MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 |
    C_i'45'opend_2726 MAlonzo.Code.Once.LinCore.Events.Semantics.T_OpPath_1224 |
    C_i'45'case'8321'_2752 | C_i'45'case'8322'_2778 |
    C_i'45'ecase'8321'_2804 | C_i'45'ecase'8322'_2830 |
    C_i'45'call_2854 | C_i'45'ret_2880 | C_i'45'reti_2894 |
    C_i'45'loop_2920 | C_i'45'icall_2954 | C_i'45'oncify_2988 |
    C_i'45'icallω_3022 MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
                       MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                       MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_i'45'iobs_3052 |
    C_i'45'ccopy_3086 MAlonzo.Code.Once.LinCore.Core.Values.T_Lam_922
                      MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                      MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_i'45'ncopy_3112 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                      MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_i'45'lcopy_3134 | C_i'45'cfree_3168 | C_i'45'nfree_3194 |
    C_i'45'open1_3228 | C_i'45'nopen_3254 |
    C_i'45'reclose_3290 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                        MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_i'45'recloseν_3318 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                         MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 |
    C_i'45'fopen_3352 | C_i'45'fopenν_3378
-- Once.LinCore.Image.Run.shuffle-quiet
d_shuffle'45'quiet_3918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Ins'7477'_1270 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  T_Shuffle_2222 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_shuffle'45'quiet_3918 = erased
-- Once.LinCore.Image.Run.halted-stuck
d_halted'45'stuck_3948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_StepI_2606 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_halted'45'stuck_3948 = erased
