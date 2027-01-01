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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Last where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Meaning
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.IsMul
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Events.Total
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Arm.Recursion.Last._.Sig
d_Sig_22 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.scod
d_scod_26 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_scod_26 ~v0 ~v1 ~v2 = du_scod_26
du_scod_26 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_scod_26 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_scod_700
-- Once.LinCore.VCode.Arm.Recursion.Last._.sdom
d_sdom_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_sdom_28 ~v0 ~v1 ~v2 = du_sdom_28
du_sdom_28 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_sdom_28 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
-- Once.LinCore.VCode.Arm.Recursion.Last._.toF
d_toF_32 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
d_toF_32 ~v0 ~v1 ~v2 = du_toF_32
du_toF_32 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> AgdaAny
du_toF_32 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_toF_548
-- Once.LinCore.VCode.Arm.Recursion.Last._.⌜_⌝
d_'8988'_'8989'_34 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_34 ~v0 ~v1 ~v2 = du_'8988'_'8989'_34
du_'8988'_'8989'_34 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_34
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.VCode.Arm.Recursion.Last._.Sig.info
d_info_38 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_38 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Sig.sA
d_sA_40 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_40 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Sig.sB
d_sB_42 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_42 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.opF
d_opF_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
d_opF_46 v0 v1 ~v2 = du_opF_46 v0 v1
du_opF_46 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  AgdaAny -> MAlonzo.Code.Once.IR.Semantics.Trace.T_T_112
du_opF_46 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Core.Meaning.d_opF_798 (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.MV
d_MV_50 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.mvF
d_mvF_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_mvF_54 ~v0 ~v1 ~v2 = du_mvF_54
du_mvF_54 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  AgdaAny -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_mvF_54 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_mvF_1044
-- Once.LinCore.VCode.Arm.Recursion.Last._.er
d_er_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
d_er_78 v0 v1 ~v2 = du_er_78 v0 v1
du_er_78 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
du_er_78 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.SV
d_SV_82 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.Asg
d_Asg_148 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.Mt
d_Mt_152 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.Asg.at
d_at_188 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> ()
d_at_188 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last._.Asg.cl
d_cl_190 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Events.Total.T__'126'__1866 ->
  AgdaAny -> AgdaAny
d_cl_190 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.d_cl_1256 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.IsAdd
d_IsAdd_228 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.IsMul
d_IsMul_244 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.isAddSem
d_isAddSem_260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isAddSem_260 ~v0 ~v1 ~v2 = du_isAddSem_260
du_isAddSem_260 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isAddSem_260 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAddSem_1534 v2
-- Once.LinCore.VCode.Arm.Recursion.Last._.isMulSem
d_isMulSem_262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_isMulSem_262 ~v0 ~v1 ~v2 = du_isMulSem_262
du_isMulSem_262 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_isMulSem_262 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isMulSem_1544 v2
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ
d_Univ_266 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.Last._.cty
d_cty_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cty_270 ~v0 ~v1 ~v2 = du_cty_270
du_cty_270 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_cty_270
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_cty_3086
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.cts
d_cts_274 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_274 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.cts⊆
d_cts'8838'_276 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_276 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.keys
d_keys_278 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_278 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.lct
d_lct_280 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_280 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.nus
d_nus_282 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_282 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.obs
d_obs_284 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_284 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.ops
d_ops_286 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_286 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.tys
d_tys_288 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_288 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Univ.tys-cl
d_tys'45'cl_290 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_290 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.Cut
d_Cut_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Cut_1280 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.Join
d_Join_1282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Join_1282 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.Kids
d_Kids_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Kids_1284 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.Sides
d_Sides_1286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Sides_1286 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.Words
d_Words_1288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Words_1288 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.ans
d_ans_1290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer]
d_ans_1290 ~v0 ~v1 ~v2 = du_ans_1290
du_ans_1290 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer]
du_ans_1290 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ans_10224 v3 v4 v5
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.a₀
d_a'8320'_1292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_a'8320'_1292 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11
               ~v12
  = du_a'8320'_1292 v7
du_a'8320'_1292 :: Integer -> Integer
du_a'8320'_1292 v0 = coe v0
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.aₗ
d_a'8343'_1294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_a'8343'_1294 ~v0 ~v1 ~v2 = du_a'8343'_1294
du_a'8343'_1294 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_a'8343'_1294 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_a'8343'_10220 v4
      v5 v6
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.brtOn
d_brtOn_1296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_brtOn_1296 ~v0 ~v1 ~v2 = du_brtOn_1296
du_brtOn_1296 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_brtOn_1296 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_brtOn_11150 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.b₀
d_b'8320'_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_b'8320'_1298 ~v0 ~v1 ~v2 = du_b'8320'_1298
du_b'8320'_1298 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_b'8320'_1298 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_b'8320'_10222 v4
      v5 v6
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.callL
d_callL_1300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_callL_1300 ~v0 ~v1 ~v2 = du_callL_1300
du_callL_1300 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_callL_1300 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_callL_10492 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.consR
d_consR_1302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_1302 ~v0 ~v1 ~v2 = du_consR_1302
du_consR_1302 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_1302 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_consR_10758 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.const
d_const_1304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_const_1304 ~v0 ~v1 ~v2 = du_const_1304
du_const_1304 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_const_1304 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_const_10326 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cut
d_cut_1306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cut_1306 v0 ~v1 v2 = du_cut_1306 v0 v2
du_cut_1306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cut_1306 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cut_10396 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutIn
d_cutIn_1308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutIn_1308 v0 ~v1 v2 = du_cutIn_1308 v0 v2
du_cutIn_1308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutIn_1308 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutIn_10682
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutK
d_cutK_1310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutK_1310 v0 ~v1 v2 = du_cutK_1310 v0 v2
du_cutK_1310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutK_1310 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutK_10680 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutLeaf
d_cutLeaf_1312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutLeaf_1312 ~v0 ~v1 ~v2 = du_cutLeaf_1312
du_cutLeaf_1312 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutLeaf_1312 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cutLeaf_10824 v10
      v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutP
d_cutP_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutP_1314 v0 ~v1 v2 = du_cutP_1314 v0 v2
du_cutP_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutP_1314 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutP_10710 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutX
d_cutX_1316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutX_1316 v0 ~v1 v2 = du_cutX_1316 v0 v2
du_cutX_1316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutX_1316 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutX_10840 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutXIn
d_cutXIn_1318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutXIn_1318 v0 ~v1 v2 = du_cutXIn_1318 v0 v2
du_cutXIn_1318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutXIn_1318 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutXIn_10842
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutXP
d_cutXP_1320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutXP_1320 v0 ~v1 v2 = du_cutXP_1320 v0 v2
du_cutXP_1320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutXP_1320 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutXP_10852
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cuts
d_cuts_1322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cuts_1322 v0 ~v1 v2 = du_cuts_1322 v0 v2
du_cuts_1322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cuts_1322 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cuts_10436 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutsAt
d_cutsAt_1324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_cutsAt_1324 ~v0 ~v1 ~v2 = du_cutsAt_1324
du_cutsAt_1324 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_cutsAt_1324 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cutsAt_10672 v4 v5
      v6 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutsK
d_cutsK_1326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsK_1326 v0 ~v1 v2 = du_cutsK_1326 v0 v2
du_cutsK_1326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsK_1326 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsK_10766
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutsKs
d_cutsKs_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsKs_1328 v0 ~v1 v2 = du_cutsKs_1328 v0 v2
du_cutsKs_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsKs_1328 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsKs_10768
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutsX
d_cutsX_1330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsX_1330 v0 ~v1 v2 = du_cutsX_1330 v0 v2
du_cutsX_1330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsX_1330 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsX_10892
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.cutsXs
d_cutsXs_1332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsXs_1332 v0 ~v1 v2 = du_cutsXs_1332 v0 v2
du_cutsXs_1332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsXs_1332 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsXs_10894
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.early
d_early_1334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_early_1334 ~v0 ~v1 ~v2 = du_early_1334
du_early_1334 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_early_1334 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_early_10324 v4 v5
      v6 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.earlyK
d_earlyK_1336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_earlyK_1336 ~v0 ~v1 ~v2 = du_earlyK_1336
du_earlyK_1336 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_earlyK_1336 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_earlyK_11242 v3 v4
      v5 v7 v10 v11 v12 v13 v14
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.env
d_env_1338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer] -> Integer -> Maybe Integer
d_env_1338 ~v0 ~v1 ~v2 = du_env_1338
du_env_1338 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer] -> Integer -> Maybe Integer
du_env_1338 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_10244 v3 v4 v5
      v6 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.fieldV
d_fieldV_1340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_fieldV_1340 ~v0 ~v1 ~v2 = du_fieldV_1340
du_fieldV_1340 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_fieldV_1340 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldV_10626 v4
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.fieldsLast
d_fieldsLast_1342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fieldsLast_1342 ~v0 ~v1 ~v2 = du_fieldsLast_1342
du_fieldsLast_1342 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fieldsLast_1342 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldsLast_10640
      v4 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.fold0
d_fold0_1344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fold0_1344 ~v0 ~v1 ~v2 = du_fold0_1344
du_fold0_1344 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fold0_1344 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fold0_10608 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.foldFun
d_foldFun_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_foldFun_1346 v0 ~v1 v2 = du_foldFun_1346 v0 v2
du_foldFun_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_foldFun_1346 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_foldFun_11270
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.foldOp
d_foldOp_1348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_foldOp_1348 ~v0 ~v1 ~v2 = du_foldOp_1348
du_foldOp_1348 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_foldOp_1348 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_foldOp_10596 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.freshL
d_freshL_1350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> [Integer]
d_freshL_1350 ~v0 ~v1 ~v2 = du_freshL_1350
du_freshL_1350 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> [Integer]
du_freshL_1350 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freshL_11004 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.h
d_h_1352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_h_1352 ~v0 ~v1 ~v2 = du_h_1352
du_h_1352 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_h_1352 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_10214 v3
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.heldAt
d_heldAt_1354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> Integer -> Maybe Integer
d_heldAt_1354 ~v0 ~v1 ~v2 = du_heldAt_1354
du_heldAt_1354 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> Integer -> Maybe Integer
du_heldAt_1354 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heldAt_10230 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.heldIx
d_heldIx_1356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
d_heldIx_1356 ~v0 ~v1 ~v2 = du_heldIx_1356
du_heldIx_1356 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
du_heldIx_1356 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heldIx_10364 v10
      v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.hold
d_hold_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hold_1358 ~v0 ~v1 ~v2 = du_hold_1358
du_hold_1358 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hold_1358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_hold_10390 v4 v5
      v6 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.holdAt
d_holdAt_1360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_holdAt_1360 ~v0 ~v1 ~v2 = du_holdAt_1360
du_holdAt_1360 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_holdAt_1360 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_holdAt_10378 v4 v5
      v6 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.idxV
d_idxV_1362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
d_idxV_1362 ~v0 ~v1 ~v2 = du_idxV_1362
du_idxV_1362 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
du_idxV_1362 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_idxV_10802 v10 v11
      v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinC
d_joinC_1364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinC_1364 v0 ~v1 v2 = du_joinC_1364 v0 v2
du_joinC_1364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinC_1364 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinC_10972
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinK
d_joinK_1366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinK_1366 v0 ~v1 v2 = du_joinK_1366 v0 v2
du_joinK_1366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinK_1366 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinK_10990
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinL
d_joinL_1368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> Integer
d_joinL_1368 ~v0 ~v1 ~v2 = du_joinL_1368
du_joinL_1368 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> Integer
du_joinL_1368 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinL_11036 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinN
d_joinN_1370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
d_joinN_1370 ~v0 ~v1 ~v2 = du_joinN_1370
du_joinN_1370 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
du_joinN_1370 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinN_10924 v10
      v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinP
d_joinP_1372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinP_1372 v0 ~v1 v2 = du_joinP_1372 v0 v2
du_joinP_1372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinP_1372 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinP_11118
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinR
d_joinR_1374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinR_1374 ~v0 ~v1 ~v2 = du_joinR_1374
du_joinR_1374 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinR_1374 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinR_10956 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinT
d_joinT_1376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinT_1376 ~v0 ~v1 ~v2 = du_joinT_1376
du_joinT_1376 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinT_1376 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinT_10948 v10
      v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.joinW
d_joinW_1378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinW_1378 v0 ~v1 v2 = du_joinW_1378 v0 v2
du_joinW_1378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinW_1378 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinW_10962
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.keeps
d_keeps_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_keeps_1380 ~v0 ~v1 ~v2 = du_keeps_1380
du_keeps_1380 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_keeps_1380 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_keeps_10472 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.lastBy
d_lastBy_1382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastBy_1382 v0 ~v1 v2 = du_lastBy_1382 v0 v2
du_lastBy_1382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastBy_1382 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lastBy_11192
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.lastJ
d_lastJ_1384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastJ_1384 ~v0 ~v1 ~v2 = du_lastJ_1384
du_lastJ_1384 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastJ_1384 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastJ_11044 v2 v3
      v4 v5 v7 v10 v11 v12 v13 v14
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.lastL
d_lastL_1386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_lastL_1386 ~v0 ~v1 ~v2 = du_lastL_1386
du_lastL_1386 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_lastL_1386 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastL_11030 v2 v3
      v4 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.lastP
d_lastP_1388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastP_1388 ~v0 ~v1 ~v2 = du_lastP_1388
du_lastP_1388 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastP_1388 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastP_11158 v2 v3
      v4 v5 v7 v10 v11 v12 v13 v14
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.lastT
d_lastT_1390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_lastT_1390 ~v0 ~v1 ~v2 = du_lastT_1390
du_lastT_1390 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_lastT_1390 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastT_11022 v2 v3
      v4 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.ldK
d_ldK_1392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_ldK_1392 ~v0 ~v1 ~v2 = du_ldK_1392
du_ldK_1392 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_ldK_1392 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldK_10518 v3 v4
      v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.moves
d_moves_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_moves_1394 ~v0 ~v1 ~v2 = du_moves_1394
du_moves_1394 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_moves_1394 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_moves_10524 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.moves′
d_moves'8242'_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_moves'8242'_1396 ~v0 ~v1 ~v2 = du_moves'8242'_1396
du_moves'8242'_1396 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_moves'8242'_1396 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_moves'8242'_10938
      v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.newOf
d_newOf_1398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> [Integer]
d_newOf_1398 ~v0 ~v1 ~v2 = du_newOf_1398
du_newOf_1398 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> [Integer]
du_newOf_1398 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_newOf_10258 v4 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.nextL
d_nextL_1400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nextL_1400 ~v0 ~v1 ~v2 = du_nextL_1400
du_nextL_1400 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_nextL_1400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextL_10496 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.nilL
d_nilL_1402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nilL_1402 ~v0 ~v1 ~v2 = du_nilL_1402
du_nilL_1402 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_nilL_1402 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilL_10494 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.nilOf
d_nilOf_1404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilOf_1404 ~v0 ~v1 ~v2 = du_nilOf_1404
du_nilOf_1404 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nilOf_1404 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilOf_10620 v4 v5
      v8 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.nilW
d_nilW_1406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilW_1406 ~v0 ~v1 ~v2 = du_nilW_1406
du_nilW_1406 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nilW_1406 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilW_10530 v8 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.ofK
d_ofK_1408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> Bool
d_ofK_1408 ~v0 ~v1 ~v2 = du_ofK_1408
du_ofK_1408 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> Bool
du_ofK_1408 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ofK_10534 v4 v5
      v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.oneW
d_oneW_1410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_oneW_1410 v0 ~v1 v2 = du_oneW_1410 v0 v2
du_oneW_1410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_oneW_1410 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_oneW_10270 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.opR
d_opR_1412 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opR_1412 ~v0 ~v1 ~v2 = du_opR_1412
du_opR_1412 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opR_1412 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_opR_10702 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.pairR
d_pairR_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pairR_1414 ~v0 ~v1 ~v2 = du_pairR_1414
du_pairR_1414 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pairR_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pairR_10694 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.pops
d_pops_1416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pops_1416 ~v0 ~v1 ~v2 = du_pops_1416
du_pops_1416 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pops_1416 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pops_10474 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.popsTo
d_popsTo_1418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popsTo_1418 ~v0 ~v1 ~v2 = du_popsTo_1418
du_popsTo_1418 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popsTo_1418 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popsTo_11012 v10
      v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.preL
d_preL_1420 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_preL_1420 ~v0 ~v1 ~v2 = du_preL_1420
du_preL_1420 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_preL_1420 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_preL_11210 v3 v4
      v5 v7 v10 v11 v12 v13 v14
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.readsH
d_readsH_1422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_readsH_1422 ~v0 ~v1 ~v2 = du_readsH_1422
du_readsH_1422 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_readsH_1422 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsH_10658 v4 v5
      v6 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.readsK
d_readsK_1424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_readsK_1424 ~v0 ~v1 ~v2 = du_readsK_1424
du_readsK_1424 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_readsK_1424 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsK_10562 v4 v5
      v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.room
d_room_1426 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_room_1426 ~v0 ~v1 ~v2 = du_room_1426
du_room_1426 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_room_1426 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_room_11266 v5 v6
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.sameH
d_sameH_1428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_sameH_1428 ~v0 ~v1 ~v2 = du_sameH_1428
du_sameH_1428 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_sameH_1428 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sameH_10354 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.sideW
d_sideW_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideW_1430 v0 ~v1 v2 = du_sideW_1430 v0 v2
du_sideW_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideW_1430 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sideW_11072
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.sidesOf
d_sidesOf_1432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sidesOf_1432 v0 ~v1 v2 = du_sidesOf_1432 v0 v2
du_sidesOf_1432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sidesOf_1432 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sidesOf_11084
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.sidesP
d_sidesP_1434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sidesP_1434 v0 ~v1 v2 = du_sidesP_1434 v0 v2
du_sidesP_1434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sidesP_1434 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sidesP_11104
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.sinkL
d_sinkL_1436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_sinkL_1436 ~v0 ~v1 ~v2 = du_sinkL_1436
du_sinkL_1436 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_sinkL_1436 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sinkL_10256
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.split
d_split_1438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_split_1438 v0 ~v1 v2 = du_split_1438 v0 v2
du_split_1438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_split_1438 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_split_10460
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.subK
d_subK_1440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_subK_1440 ~v0 ~v1 ~v2 = du_subK_1440
du_subK_1440 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_subK_1440 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_subK_10540 v4 v5
      v8 v10 v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.swapF
d_swapF_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_swapF_1442 ~v0 ~v1 ~v2 = du_swapF_1442
du_swapF_1442 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_swapF_1442 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_swapF_10632 v4 v10
      v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.sym
d_sym_1444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_sym_1444 ~v0 ~v1 ~v2 = du_sym_1444
du_sym_1444 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_sym_1444 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sym_10216 v3
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.test
d_test_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_test_1446 ~v0 ~v1 ~v2 = du_test_1446
du_test_1446 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_test_1446 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_test_10504 v3 v10
      v11
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.testM
d_testM_1448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_testM_1448 ~v0 ~v1 ~v2 = du_testM_1448
du_testM_1448 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_testM_1448 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_testM_10510 v3 v4
      v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.wanted?
d_wanted'63'_1450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_wanted'63'_1450 ~v0 ~v1 ~v2 = du_wanted'63'_1450
du_wanted'63'_1450 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_wanted'63'_1450 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wanted'63'_10254
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.wordV
d_wordV_1452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_wordV_1452 ~v0 ~v1 ~v2 = du_wordV_1452
du_wordV_1452 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_wordV_1452 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wordV_10586 v10
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.words
d_words_1454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_words_1454 v0 ~v1 v2 = du_words_1454 v0 v2
du_words_1454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_words_1454 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_words_10268
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last._.Lowering.TreeRecCode.zero?
d_zero'63'_1456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_zero'63'_1456 ~v0 ~v1 ~v2 = du_zero'63'_1456
du_zero'63'_1456 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_zero'63'_1456 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_zero'63'_10584 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.Cut
d_Cut_2020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Cut_2020 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.Join
d_Join_2022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Join_2022 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.Kids
d_Kids_2024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Kids_2024 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.Sides
d_Sides_2026 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Sides_2026 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.Words
d_Words_2028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Words_2028 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.ans
d_ans_2030 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer]
d_ans_2030 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_ans_2030
du_ans_2030 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer]
du_ans_2030 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ans_10224 v1 v2 v3
      v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.a₀
d_a'8320'_2032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_a'8320'_2032 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12 ~v13 ~v14 ~v15 v16 ~v17 ~v18 ~v19 ~v20 ~v21
  = du_a'8320'_2032 v16
du_a'8320'_2032 :: Integer -> Integer
du_a'8320'_2032 v0 = coe v0
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.aₗ
d_a'8343'_2034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_a'8343'_2034 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12 ~v13
  = du_a'8343'_2034
du_a'8343'_2034 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_a'8343'_2034 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_a'8343'_10220 v2
      v3 v4
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.brtOn
d_brtOn_2036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_brtOn_2036 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_brtOn_2036
du_brtOn_2036 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_brtOn_2036 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_brtOn_11150 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.b₀
d_b'8320'_2038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_b'8320'_2038 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12 ~v13
  = du_b'8320'_2038
du_b'8320'_2038 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_b'8320'_2038 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_b'8320'_10222 v2
      v3 v4
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.callL
d_callL_2040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_callL_2040 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_callL_2040
du_callL_2040 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_callL_2040 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_callL_10492 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.consR
d_consR_2042 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_2042 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_consR_2042
du_consR_2042 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_2042 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_consR_10758 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.const
d_const_2044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_const_2044 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_const_2044
du_const_2044 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_const_2044 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_const_10326 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cut
d_cut_2046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cut_2046 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_cut_2046 v0 v2 v4 v5
du_cut_2046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cut_2046 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cut_10396 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutIn
d_cutIn_2048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutIn_2048 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_cutIn_2048 v0 v2 v4 v5
du_cutIn_2048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutIn_2048 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutIn_10682
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutK
d_cutK_2050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutK_2050 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_cutK_2050 v0 v2 v4 v5
du_cutK_2050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutK_2050 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutK_10680 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutLeaf
d_cutLeaf_2052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutLeaf_2052 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12 ~v13
  = du_cutLeaf_2052
du_cutLeaf_2052 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutLeaf_2052 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cutLeaf_10824 v8
      v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutP
d_cutP_2054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutP_2054 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_cutP_2054 v0 v2 v4 v5
du_cutP_2054 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutP_2054 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutP_10710 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutX
d_cutX_2056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutX_2056 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_cutX_2056 v0 v2 v4 v5
du_cutX_2056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutX_2056 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutX_10840 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutXIn
d_cutXIn_2058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutXIn_2058 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_cutXIn_2058 v0 v2 v4 v5
du_cutXIn_2058 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutXIn_2058 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutXIn_10842
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutXP
d_cutXP_2060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutXP_2060 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_cutXP_2060 v0 v2 v4 v5
du_cutXP_2060 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutXP_2060 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutXP_10852
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cuts
d_cuts_2062 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cuts_2062 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_cuts_2062 v0 v2 v4 v5
du_cuts_2062 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cuts_2062 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cuts_10436 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutsAt
d_cutsAt_2064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_cutsAt_2064 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_cutsAt_2064
du_cutsAt_2064 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_cutsAt_2064 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cutsAt_10672 v2 v3
      v4 v8 v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutsK
d_cutsK_2066 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsK_2066 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_cutsK_2066 v0 v2 v4 v5
du_cutsK_2066 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsK_2066 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsK_10766
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutsKs
d_cutsKs_2068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsKs_2068 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_cutsKs_2068 v0 v2 v4 v5
du_cutsKs_2068 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsKs_2068 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsKs_10768
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutsX
d_cutsX_2070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsX_2070 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_cutsX_2070 v0 v2 v4 v5
du_cutsX_2070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsX_2070 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsX_10892
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.cutsXs
d_cutsXs_2072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsXs_2072 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_cutsXs_2072 v0 v2 v4 v5
du_cutsXs_2072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsXs_2072 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsXs_10894
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.early
d_early_2074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_early_2074 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_early_2074
du_early_2074 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_early_2074 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_early_10324 v2 v3
      v4 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.earlyK
d_earlyK_2076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_earlyK_2076 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_earlyK_2076
du_earlyK_2076 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_earlyK_2076 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_earlyK_11242 v1 v2
      v3 v5 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.env
d_env_2078 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer] -> Integer -> Maybe Integer
d_env_2078 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_env_2078
du_env_2078 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer] -> Integer -> Maybe Integer
du_env_2078 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_10244 v1 v2 v3
      v4 v8 v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.fieldV
d_fieldV_2080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_fieldV_2080 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_fieldV_2080
du_fieldV_2080 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_fieldV_2080 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldV_10626 v2 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.fieldsLast
d_fieldsLast_2082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fieldsLast_2082 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13
  = du_fieldsLast_2082
du_fieldsLast_2082 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fieldsLast_2082 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldsLast_10640
      v2 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.fold0
d_fold0_2084 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fold0_2084 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_fold0_2084
du_fold0_2084 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fold0_2084 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fold0_10608 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.foldFun
d_foldFun_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_foldFun_2086 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13
  = du_foldFun_2086 v0 v2 v4 v5
du_foldFun_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_foldFun_2086 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_foldFun_11270
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.foldOp
d_foldOp_2088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_foldOp_2088 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_foldOp_2088
du_foldOp_2088 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_foldOp_2088 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_foldOp_10596 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.freshL
d_freshL_2090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> [Integer]
d_freshL_2090 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_freshL_2090
du_freshL_2090 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> [Integer]
du_freshL_2090 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freshL_11004 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.h
d_h_2092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_h_2092 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
         ~v13
  = du_h_2092
du_h_2092 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_h_2092 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_10214 v1
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.heldAt
d_heldAt_2094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> Integer -> Maybe Integer
d_heldAt_2094 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_heldAt_2094
du_heldAt_2094 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> Integer -> Maybe Integer
du_heldAt_2094 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heldAt_10230 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.heldIx
d_heldIx_2096 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
d_heldIx_2096 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_heldIx_2096
du_heldIx_2096 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
du_heldIx_2096 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heldIx_10364 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.hold
d_hold_2098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hold_2098 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_hold_2098
du_hold_2098 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hold_2098 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_hold_10390 v2 v3
      v4 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.holdAt
d_holdAt_2100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_holdAt_2100 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_holdAt_2100
du_holdAt_2100 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_holdAt_2100 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_holdAt_10378 v2 v3
      v4 v8 v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.idxV
d_idxV_2102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
d_idxV_2102 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_idxV_2102
du_idxV_2102 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
du_idxV_2102 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_idxV_10802 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinC
d_joinC_2104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinC_2104 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinC_2104 v0 v2 v4 v5
du_joinC_2104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinC_2104 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinC_10972
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinK
d_joinK_2106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinK_2106 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinK_2106 v0 v2 v4 v5
du_joinK_2106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinK_2106 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinK_10990
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinL
d_joinL_2108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> Integer
d_joinL_2108 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinL_2108
du_joinL_2108 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> Integer
du_joinL_2108 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinL_11036 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinN
d_joinN_2110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
d_joinN_2110 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinN_2110
du_joinN_2110 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
du_joinN_2110 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinN_10924 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinP
d_joinP_2112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinP_2112 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinP_2112 v0 v2 v4 v5
du_joinP_2112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinP_2112 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinP_11118
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinR
d_joinR_2114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinR_2114 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinR_2114
du_joinR_2114 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinR_2114 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinR_10956 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinT
d_joinT_2116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinT_2116 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinT_2116
du_joinT_2116 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinT_2116 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinT_10948 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.joinW
d_joinW_2118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinW_2118 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinW_2118 v0 v2 v4 v5
du_joinW_2118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinW_2118 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinW_10962
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.keeps
d_keeps_2120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_keeps_2120 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_keeps_2120
du_keeps_2120 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_keeps_2120 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_keeps_10472 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.lastBy
d_lastBy_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastBy_2122 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_lastBy_2122 v0 v2 v4 v5
du_lastBy_2122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastBy_2122 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lastBy_11192
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.lastJ
d_lastJ_2124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastJ_2124 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_lastJ_2124
du_lastJ_2124 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastJ_2124 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastJ_11044 v0 v1
      v2 v3 v5 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.lastL
d_lastL_2126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_lastL_2126 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_lastL_2126
du_lastL_2126 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_lastL_2126 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastL_11030 v0 v1
      v2 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.lastP
d_lastP_2128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastP_2128 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_lastP_2128
du_lastP_2128 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastP_2128 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastP_11158 v0 v1
      v2 v3 v5 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.lastT
d_lastT_2130 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_lastT_2130 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_lastT_2130
du_lastT_2130 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_lastT_2130 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastT_11022 v0 v1
      v2 v8 v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.ldK
d_ldK_2132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_ldK_2132 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_ldK_2132
du_ldK_2132 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_ldK_2132 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldK_10518 v1 v2 v8
      v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.moves
d_moves_2134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_moves_2134 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_moves_2134
du_moves_2134 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_moves_2134 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_moves_10524 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.moves′
d_moves'8242'_2136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_moves'8242'_2136 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 ~v12 ~v13
  = du_moves'8242'_2136
du_moves'8242'_2136 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_moves'8242'_2136 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_moves'8242'_10938
      v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.newOf
d_newOf_2138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> [Integer]
d_newOf_2138 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_newOf_2138
du_newOf_2138 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> [Integer]
du_newOf_2138 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_newOf_10258 v2 v8
      v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.nextL
d_nextL_2140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nextL_2140 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_nextL_2140
du_nextL_2140 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_nextL_2140 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextL_10496 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.nilL
d_nilL_2142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nilL_2142 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_nilL_2142
du_nilL_2142 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_nilL_2142 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilL_10494 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.nilOf
d_nilOf_2144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilOf_2144 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_nilOf_2144
du_nilOf_2144 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nilOf_2144 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilOf_10620 v2 v3
      v6 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.nilW
d_nilW_2146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilW_2146 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_nilW_2146
du_nilW_2146 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nilW_2146 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilW_10530 v6 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.ofK
d_ofK_2148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> Bool
d_ofK_2148 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_ofK_2148
du_ofK_2148 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> Bool
du_ofK_2148 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ofK_10534 v2 v3 v8
      v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.oneW
d_oneW_2150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_oneW_2150 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_oneW_2150 v0 v2 v4 v5
du_oneW_2150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_oneW_2150 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_oneW_10270 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.opR
d_opR_2152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opR_2152 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_opR_2152
du_opR_2152 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opR_2152 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_opR_10702 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.pairR
d_pairR_2154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pairR_2154 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_pairR_2154
du_pairR_2154 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pairR_2154 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pairR_10694 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.pops
d_pops_2156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pops_2156 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_pops_2156
du_pops_2156 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pops_2156 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pops_10474 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.popsTo
d_popsTo_2158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popsTo_2158 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_popsTo_2158
du_popsTo_2158 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popsTo_2158 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popsTo_11012 v8 v9
      v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.preL
d_preL_2160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_preL_2160 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_preL_2160
du_preL_2160 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_preL_2160 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_preL_11210 v1 v2
      v3 v5 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.readsH
d_readsH_2162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_readsH_2162 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_readsH_2162
du_readsH_2162 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_readsH_2162 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsH_10658 v2 v3
      v4 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.readsK
d_readsK_2164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_readsK_2164 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_readsK_2164
du_readsK_2164 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_readsK_2164 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsK_10562 v2 v3
      v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.room
d_room_2166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_room_2166 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_room_2166
du_room_2166 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
du_room_2166 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_room_11266 v3 v4
      v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.sameH
d_sameH_2168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_sameH_2168 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_sameH_2168
du_sameH_2168 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_sameH_2168 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sameH_10354 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.sideW
d_sideW_2170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideW_2170 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_sideW_2170 v0 v2 v4 v5
du_sideW_2170 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideW_2170 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sideW_11072
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.sidesOf
d_sidesOf_2172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sidesOf_2172 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
               ~v13
  = du_sidesOf_2172 v0 v2 v4 v5
du_sidesOf_2172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sidesOf_2172 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sidesOf_11084
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.sidesP
d_sidesP_2174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sidesP_2174 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_sidesP_2174 v0 v2 v4 v5
du_sidesP_2174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sidesP_2174 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sidesP_11104
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.sinkL
d_sinkL_2176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_sinkL_2176 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_sinkL_2176
du_sinkL_2176 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_sinkL_2176 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sinkL_10256
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.split
d_split_2178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_split_2178 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_split_2178 v0 v2 v4 v5
du_split_2178 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_split_2178 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_split_10460
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.subK
d_subK_2180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_subK_2180 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_subK_2180
du_subK_2180 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_subK_2180 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_subK_10540 v2 v3
      v6 v8 v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.swapF
d_swapF_2182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_swapF_2182 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_swapF_2182
du_swapF_2182 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_swapF_2182 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_swapF_10632 v2 v8
      v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.sym
d_sym_2184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_sym_2184 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_sym_2184
du_sym_2184 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
du_sym_2184 v0 v1 v2 v3 v4 v5 v6 v7
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sym_10216 v1
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.test
d_test_2186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_test_2186 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_test_2186
du_test_2186 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_test_2186 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_test_10504 v1 v8
      v9
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.testM
d_testM_2188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_testM_2188 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_testM_2188
du_testM_2188 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_testM_2188 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_testM_10510 v1 v2
      v8 v9 v10
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.wanted?
d_wanted'63'_2190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_wanted'63'_2190 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13
  = du_wanted'63'_2190
du_wanted'63'_2190 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_wanted'63'_2190 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wanted'63'_10254
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.wordV
d_wordV_2192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_wordV_2192 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_wordV_2192
du_wordV_2192 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_wordV_2192 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wordV_10586 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.words
d_words_2194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_words_2194 v0 ~v1 v2 ~v3 v4 v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_words_2194 v0 v2 v4 v5
du_words_2194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_words_2194 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_words_10268
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.TreeRecCode.zero?
d_zero'63'_2196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_zero'63'_2196 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 ~v13
  = du_zero'63'_2196
du_zero'63'_2196 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_zero'63'_2196 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_zero'63'_10584 v8
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.Cut
d_Cut_2200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Cut_2200 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.Join
d_Join_2202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Join_2202 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.Kids
d_Kids_2204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Kids_2204 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.Sides
d_Sides_2206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Sides_2206 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.Words
d_Words_2208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> ()
d_Words_2208 = erased
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.ans
d_ans_2210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer]
d_ans_2210 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 ~v11 ~v12 ~v13
  = du_ans_2210 v7 v8 v9
du_ans_2210 ::
  Integer -> Integer -> Integer -> Integer -> [Integer]
du_ans_2210 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ans_10224 (coe v0)
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.a₀
d_a'8320'_2212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_a'8320'_2212 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11
               ~v12 ~v13
  = du_a'8320'_2212 v8
du_a'8320'_2212 :: Integer -> Integer
du_a'8320'_2212 v0 = coe v0
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.aₗ
d_a'8343'_2214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_a'8343'_2214 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
               ~v13
  = du_a'8343'_2214 v8 v9 v10
du_a'8343'_2214 :: Integer -> Integer -> [Integer] -> Integer
du_a'8343'_2214 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_a'8343'_10220
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.brtOn
d_brtOn_2216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_brtOn_2216 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_brtOn_2216
du_brtOn_2216 ::
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_brtOn_2216
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_brtOn_11150
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.b₀
d_b'8320'_2218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_b'8320'_2218 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
               ~v13
  = du_b'8320'_2218 v8 v9 v10
du_b'8320'_2218 :: Integer -> Integer -> [Integer] -> Integer
du_b'8320'_2218 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_b'8320'_10222
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.callL
d_callL_2220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_callL_2220 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_callL_2220
du_callL_2220 :: Integer -> Integer
du_callL_2220
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_callL_10492
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.consR
d_consR_2222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consR_2222 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_consR_2222
du_consR_2222 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consR_2222
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_consR_10758
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.const
d_const_2224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_const_2224 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_const_2224
du_const_2224 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_const_2224
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_const_10326
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cut
d_cut_2226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cut_2226 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cut_2226 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cut_2226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cut_2226 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cut_10396 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutIn
d_cutIn_2228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutIn_2228 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutIn_2228 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutIn_2228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutIn_2228 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutIn_10682
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutK
d_cutK_2230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutK_2230 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutK_2230 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutK_2230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutK_2230 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutK_10680 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutLeaf
d_cutLeaf_2232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutLeaf_2232 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               ~v12 ~v13
  = du_cutLeaf_2232
du_cutLeaf_2232 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutLeaf_2232
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cutLeaf_10824
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutP
d_cutP_2234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutP_2234 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutP_2234 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutP_2234 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutP_2234 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutP_10710 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutX
d_cutX_2236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutX_2236 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutX_2236 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutX_2236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutX_2236 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutX_10840 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutXIn
d_cutXIn_2238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutXIn_2238 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutXIn_2238 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutXIn_2238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutXIn_2238 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutXIn_10842
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutXP
d_cutXP_2240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutXP_2240 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutXP_2240 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutXP_2240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutXP_2240 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutXP_10852
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cuts
d_cuts_2242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cuts_2242 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cuts_2242 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cuts_2242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cuts_2242 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cuts_10436 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutsAt
d_cutsAt_2244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_cutsAt_2244 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
              ~v13
  = du_cutsAt_2244 v8 v9 v10
du_cutsAt_2244 ::
  Integer ->
  Integer ->
  [Integer] ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_cutsAt_2244 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_cutsAt_10672
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutsK
d_cutsK_2246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsK_2246 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutsK_2246 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutsK_2246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsK_2246 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsK_10766
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutsKs
d_cutsKs_2248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsKs_2248 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutsKs_2248 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutsKs_2248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsKs_2248 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsKs_10768
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutsX
d_cutsX_2250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsX_2250 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutsX_2250 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutsX_2250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsX_2250 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsX_10892
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.cutsXs
d_cutsXs_2252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cutsXs_2252 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_cutsXs_2252 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_cutsXs_2252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cutsXs_2252 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cutsXs_10894
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.early
d_early_2254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_early_2254 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
             ~v13
  = du_early_2254 v8 v9 v10
du_early_2254 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_early_2254 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_early_10324
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.earlyK
d_earlyK_2256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_earlyK_2256 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 v11 ~v12
              ~v13
  = du_earlyK_2256 v7 v8 v9 v11
du_earlyK_2256 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_earlyK_2256 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_earlyK_11242
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.env
d_env_2258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> [Integer] -> Integer -> Maybe Integer
d_env_2258 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10 ~v11 ~v12 ~v13
  = du_env_2258 v7 v8 v9 v10
du_env_2258 ::
  Integer ->
  Integer ->
  Integer ->
  [Integer] -> Integer -> [Integer] -> Integer -> Maybe Integer
du_env_2258 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_env_10244 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.fieldV
d_fieldV_2260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_fieldV_2260 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
              ~v13
  = du_fieldV_2260 v8
du_fieldV_2260 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_fieldV_2260 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldV_10626
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.fieldsLast
d_fieldsLast_2262 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fieldsLast_2262 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11
                  ~v12 ~v13
  = du_fieldsLast_2262 v8
du_fieldsLast_2262 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fieldsLast_2262 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldsLast_10640
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.fold0
d_fold0_2264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_fold0_2264 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_fold0_2264
du_fold0_2264 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_fold0_2264
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fold0_10608
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.foldFun
d_foldFun_2266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_foldFun_2266 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_foldFun_2266 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_foldFun_2266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_foldFun_2266 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_foldFun_11270
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.foldOp
d_foldOp_2268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_foldOp_2268 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_foldOp_2268
du_foldOp_2268 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_foldOp_2268
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_foldOp_10596
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.freshL
d_freshL_2270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> [Integer]
d_freshL_2270 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_freshL_2270
du_freshL_2270 :: Integer -> Integer -> [Integer]
du_freshL_2270
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_freshL_11004
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.h
d_h_2272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_h_2272 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
  = du_h_2272 v7
du_h_2272 :: Integer -> Integer
du_h_2272 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_h_10214 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.heldAt
d_heldAt_2274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> Integer -> Maybe Integer
d_heldAt_2274 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_heldAt_2274
du_heldAt_2274 :: [Integer] -> Integer -> Maybe Integer
du_heldAt_2274
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heldAt_10230
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.heldIx
d_heldIx_2276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
d_heldIx_2276 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_heldIx_2276
du_heldIx_2276 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
du_heldIx_2276
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_heldIx_10364
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.hold
d_hold_2278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hold_2278 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
            ~v13
  = du_hold_2278 v8 v9 v10
du_hold_2278 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hold_2278 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_hold_10390
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.holdAt
d_holdAt_2280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_holdAt_2280 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
              ~v13
  = du_holdAt_2280 v8 v9 v10
du_holdAt_2280 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_holdAt_2280 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_holdAt_10378
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.idxV
d_idxV_2282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
d_idxV_2282 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_idxV_2282
du_idxV_2282 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe Integer
du_idxV_2282
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_idxV_10802
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinC
d_joinC_2284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinC_2284 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_joinC_2284 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_joinC_2284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinC_2284 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinC_10972
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinK
d_joinK_2286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinK_2286 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_joinK_2286 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_joinK_2286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Bool ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinK_2286 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinK_10990
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinL
d_joinL_2288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> Integer
d_joinL_2288 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinL_2288
du_joinL_2288 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] -> Integer
du_joinL_2288
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinL_11036
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinN
d_joinN_2290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] -> [Integer] -> [Integer] -> [Integer]
d_joinN_2290 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinN_2290
du_joinN_2290 :: [Integer] -> [Integer] -> [Integer] -> [Integer]
du_joinN_2290
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinN_10924
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinP
d_joinP_2292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinP_2292 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_joinP_2292 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_joinP_2292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinP_2292 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinP_11118
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinR
d_joinR_2294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinR_2294 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinR_2294
du_joinR_2294 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinR_2294
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinR_10956
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinT
d_joinT_2296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinT_2296 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_joinT_2296
du_joinT_2296 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinT_2296
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_joinT_10948
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.joinW
d_joinW_2298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_joinW_2298 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_joinW_2298 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_joinW_2298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_joinW_2298 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_joinW_10962
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.keeps
d_keeps_2300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_keeps_2300 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_keeps_2300
du_keeps_2300 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_keeps_2300
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_keeps_10472
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.lastBy
d_lastBy_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastBy_2302 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_lastBy_2302 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_lastBy_2302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.T_Answer_858 ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastBy_2302 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_lastBy_11192
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.lastJ
d_lastJ_2304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastJ_2304 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 ~v10 v11 ~v12 ~v13
  = du_lastJ_2304 v6 v7 v8 v9 v11
du_lastJ_2304 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastJ_2304 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastJ_11044
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.lastL
d_lastL_2306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_lastL_2306 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_lastL_2306 v6 v7 v8
du_lastL_2306 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_lastL_2306 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastL_11030
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.lastP
d_lastP_2308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lastP_2308 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 ~v10 v11 ~v12 ~v13
  = du_lastP_2308 v6 v7 v8 v9 v11
du_lastP_2308 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lastP_2308 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastP_11158
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.lastT
d_lastT_2310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_lastT_2310 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_lastT_2310 v6 v7 v8
du_lastT_2310 ::
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_lastT_2310 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_lastT_11022
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.ldK
d_ldK_2312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_ldK_2312 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_ldK_2312 v7 v8
du_ldK_2312 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_ldK_2312 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ldK_10518 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.moves
d_moves_2314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_moves_2314 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_moves_2314
du_moves_2314 ::
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_moves_2314
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_moves_10524
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.moves′
d_moves'8242'_2316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_moves'8242'_2316 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 ~v12 ~v13
  = du_moves'8242'_2316
du_moves'8242'_2316 ::
  [Integer] ->
  [Integer] -> [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_moves'8242'_2316
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_moves'8242'_10938
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.newOf
d_newOf_2318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> [Integer]
d_newOf_2318 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_newOf_2318 v8
du_newOf_2318 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> [Integer]
du_newOf_2318 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_newOf_10258
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.nextL
d_nextL_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nextL_2320 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_nextL_2320
du_nextL_2320 :: Integer -> Integer
du_nextL_2320
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nextL_10496
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.nilL
d_nilL_2322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_nilL_2322 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_nilL_2322
du_nilL_2322 :: Integer -> Integer
du_nilL_2322
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilL_10494
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.nilOf
d_nilOf_2324 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilOf_2324 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 ~v11 v12
             ~v13
  = du_nilOf_2324 v8 v9 v12
du_nilOf_2324 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nilOf_2324 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilOf_10620
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.nilW
d_nilW_2326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_nilW_2326 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
            ~v13
  = du_nilW_2326 v12
du_nilW_2326 ::
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_nilW_2326 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_nilW_10530
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.ofK
d_ofK_2328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer -> Bool
d_ofK_2328 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 ~v11 ~v12
           ~v13
  = du_ofK_2328 v8 v9
du_ofK_2328 :: Integer -> Integer -> Integer -> Integer -> Bool
du_ofK_2328 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_ofK_10534 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.oneW
d_oneW_2330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_oneW_2330 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_oneW_2330 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_oneW_2330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_oneW_2330 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_oneW_10270 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
      (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.opR
d_opR_2332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opR_2332 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_opR_2332
du_opR_2332 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opR_2332
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_opR_10702
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.pairR
d_pairR_2334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_pairR_2334 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_pairR_2334
du_pairR_2334 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_pairR_2334
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pairR_10694
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.pops
d_pops_2336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_pops_2336 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_pops_2336
du_pops_2336 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_pops_2336
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_pops_10474
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.popsTo
d_popsTo_2338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_popsTo_2338 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13
  = du_popsTo_2338
du_popsTo_2338 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_popsTo_2338
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_popsTo_11012
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.preL
d_preL_2340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_preL_2340 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 ~v10 v11 ~v12 ~v13
  = du_preL_2340 v7 v8 v9 v11
du_preL_2340 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_preL_2340 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_preL_11210
      (coe v0) (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.readsH
d_readsH_2342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_readsH_2342 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 ~v11 ~v12
              ~v13
  = du_readsH_2342 v8 v9 v10
du_readsH_2342 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_readsH_2342 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsH_10658
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.readsK
d_readsK_2344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_readsK_2344 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 ~v11 ~v12
              ~v13
  = du_readsK_2344 v8 v9
du_readsK_2344 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_readsK_2344 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_readsK_10562
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.room
d_room_2346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Integer
d_room_2346 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10 ~v11 ~v12
            ~v13
  = du_room_2346 v9 v10
du_room_2346 :: Integer -> [Integer] -> Integer -> Integer
du_room_2346 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_room_11266
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.sameH
d_sameH_2348 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_sameH_2348 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_sameH_2348
du_sameH_2348 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_sameH_2348
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sameH_10354
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.sideW
d_sideW_2350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sideW_2350 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_sideW_2350 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_sideW_2350 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sideW_2350 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sideW_11072
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.sidesOf
d_sidesOf_2352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sidesOf_2352 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_sidesOf_2352 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_sidesOf_2352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sidesOf_2352 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sidesOf_11084
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.sidesP
d_sidesP_2354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sidesP_2354 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_sidesP_2354 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_sidesP_2354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sidesP_2354 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_sidesP_11104
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.sinkL
d_sinkL_2356 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
d_sinkL_2356 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_sinkL_2356
du_sinkL_2356 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26]
du_sinkL_2356
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sinkL_10256
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.split
d_split_2358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_split_2358 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_split_2358 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_split_2358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_split_2358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_split_10460
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.subK
d_subK_2360 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_subK_2360 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 ~v11 v12
            ~v13
  = du_subK_2360 v8 v9 v12
du_subK_2360 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_subK_2360 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_subK_10540
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.swapF
d_swapF_2362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_swapF_2362 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_swapF_2362 v8
du_swapF_2362 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_swapF_2362 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_swapF_10632
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.sym
d_sym_2364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] -> Integer
d_sym_2364 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13
  = du_sym_2364 v7
du_sym_2364 :: Integer -> Integer
du_sym_2364 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_sym_10216 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.test
d_test_2366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_test_2366 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13
  = du_test_2366 v7
du_test_2366 ::
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_test_2366 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_test_10504
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.testM
d_testM_2368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_testM_2368 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_testM_2368 v7 v8
du_testM_2368 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_testM_2368 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_testM_10510
      (coe v0) (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.wanted?
d_wanted'63'_2370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_wanted'63'_2370 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13
  = du_wanted'63'_2370
du_wanted'63'_2370 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_wanted'63'_2370
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wanted'63'_10254
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.wordV
d_wordV_2372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_wordV_2372 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13
  = du_wordV_2372
du_wordV_2372 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_wordV_2372
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_wordV_10586
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.words
d_words_2374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_words_2374 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_words_2374 v0 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_words_2374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  Integer -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_words_2374 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_words_10268
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.TR.zero?
d_zero'63'_2376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
d_zero'63'_2376 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 ~v13
  = du_zero'63'_2376
du_zero'63'_2376 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 -> Bool
du_zero'63'_2376
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_zero'63'_10584
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.swapC
d_swapC_2404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_swapC_2404 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 v20 ~v21 ~v22 v23 v24 ~v25 ~v26
             v27 ~v28 ~v29 ~v30
  = du_swapC_2404 v18 v19 v20 v23 v24 v27
du_swapC_2404 ::
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_swapC_2404 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v8 v9
        -> coe
             seq (coe v2)
             (coe
                seq (coe v8)
                (coe
                   seq (coe v9)
                   (coe
                      seq (coe v1)
                      (case coe v5 of
                         MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330 v16 v17
                           -> case coe v3 of
                                MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v20 v21
                                  -> case coe v20 of
                                       MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v23
                                         -> case coe v21 of
                                              MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v25
                                                -> coe
                                                     MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012
                                                           v25)
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012
                                                           v23))
                                                     v4
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                                                        v17 v16)
                                              _ -> MAlonzo.RTE.mazUnreachableError
                                       _ -> MAlonzo.RTE.mazUnreachableError
                                _ -> MAlonzo.RTE.mazUnreachableError
                         _ -> MAlonzo.RTE.mazUnreachableError))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.am
d_am_2452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_am_2452 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 v16 ~v17
  = du_am_2452 v16
du_am_2452 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_am_2452 v0
  = coe
      du_by_2464 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAddSem_1534
         (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.by
d_by_2464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_2464 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 v16 ~v17 v18 ~v19 ~v20
  = du_by_2464 v16 v18
du_by_2464 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_2464 v0 v1
  = if coe v1
      then coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.IsAdd.du_isAdd'45'inv_32
                (coe v0))
      else coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.IsMul.du_isMul'45'inv_32
                (coe v0))
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.fl-mt
d_fl'45'mt_2478 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_fl'45'mt_2478 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17
  = case coe v17 of
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'unit_1316
        -> coe v17
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330 v24 v25
        -> case coe v14 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v26 v27
               -> case coe v15 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v28 v29
                      -> case coe v16 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v32 v33
                             -> coe
                                  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                                  (d_fl'45'mt_2478
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                                     (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                     (coe v13) (coe v26) (coe v28) (coe v32) (coe v24))
                                  (d_fl'45'mt_2478
                                     (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                                     (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                     (coe v13) (coe v27) (coe v29) (coe v33) (coe v25))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340 v22
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inl_1340
             v22
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350 v22
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'inr_1350
             v22
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358 v21
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'var_1358
             v21
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'hidden_1364
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'hidden_1364
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lit_1370
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lit_1370
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20 v21 v25
        -> case coe v14 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v28 v29
               -> case coe v29 of
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'unit_776
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'pair_778 v30 v31
                      -> coe
                           du_lastOp_2506 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                           (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
                           (coe v12) (coe v13) (coe v28) (coe v30) (coe v31) (coe v20)
                           (coe v21) (coe v25)
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inl_780 v30
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'inr_782 v30
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'var_784 v30
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'hidden_786
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lit_790 v30 v31
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'op_792 v30 v31
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lam1_802 v30 v31 v32 v33 v34 v35 v36
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω_812 v30 v31 v32 v33 v34 v35 v36
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'lamω'7580'_822 v30 v31 v32 v33 v34 v35 v36
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'ct_824 v30
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'in_826 v30
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'cond_828 v30 v31 v32
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.C_sv'45'app_830 v30 v31
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v20
                           v21
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v29)
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                                 (coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698 (coe v28)))
                              (coe v20) (coe v25))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lam1_1410 v29
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lam1_1410
             v29
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lamω_1434 v29
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lamω_1434
             v29
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lamω'7580'_1458 v29
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'lamω'7580'_1458
             v29
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'ct_1468 v22
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'ct_1468 v22
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'in_1478 v22
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'in_1478 v22
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'cond'737'_1496 v21 v22 v24 v26 v27
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'cond'737'_1496
             v21 v22 v24 v26 v27
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'cond'691'_1514 v21 v22 v24 v26 v27
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'cond'691'_1514
             v21 v22 v24 v26 v27
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'app_1532 v19 v20 v23 v25 v26 v27 v28
        -> coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'app_1532
             v19 v20 v23 v25 v26 v27 v28
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.flP
d_flP_2488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_flP_2488 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18
  = case coe v18 of
      MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330 v25 v26
        -> case coe v16 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v27 v28
               -> case coe v17 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v31 v32
                      -> coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'pair_1330
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v14) (coe v27) (coe v31) (coe v25))
                           (d_fl'45'mt_2478
                              (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                              (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                              (coe v15) (coe v28) (coe v32) (coe v26))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Last.FL.lastOp
d_lastOp_2506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_lastOp_2506 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
              v16 v17 v18 ~v19 ~v20 ~v21 v22 ~v23 ~v24
  = du_lastOp_2506
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
      v22
du_lastOp_2506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_lastOp_2506 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17 v18 v19
  = case coe v14 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 v20 v21 v22
        -> case coe v22 of
             MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 v23 v24 v25 v26
               -> coe
                    du_by_2696 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                    (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                    (coe v13) (coe v20) (coe v21) (coe v23) (coe v24) (coe v25)
                    (coe v26) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isAddSem_1534
                             (coe v24))
                          (coe
                             MAlonzo.Code.Once.LinCore.CoreOpt.Rewrite.du_isMulSem_1544
                             (coe v24)))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldV_10626
                             (coe v8)
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldsLast_10640
                                (coe v8) (coe v15)))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d_not_22
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldV_10626
                                (coe v8)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_fieldsLast_10640
                                   (coe v8) (coe v16))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.s
d_s_2692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
d_s_2692 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
         ~v13 v14 v15 v16 v17 v18 v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25 ~v26
         ~v27 ~v28 ~v29
  = du_s_2692 v14 v15 v16 v17 v18 v19
du_s_2692 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682
du_s_2692 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 (coe v2) (coe v3)
         (coe v4) (coe v5))
-- Once.LinCore.VCode.Arm.Recursion.Last.FL._.by
d_by_2696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
d_by_2696 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19 v20 v21 v22 v23 ~v24 ~v25 ~v26 v27 ~v28 ~v29 v30 ~v31
  = du_by_2696
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
      v19 v20 v21 v22 v23 v27 v30
du_by_2696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Asg_1228 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  [MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312 ->
  Bool -> MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.T_Mt_1312
du_by_2696 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19 v20 v21 v22 v23 v24 v25
  = if coe v25
      then coe
             du_swapC_2404 (coe v18) (coe v19) (coe du_am_2452 (coe v17))
             (coe v22) (coe v23)
             (coe
                d_flP_2488 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                (coe v13) (coe v20) (coe v21)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 (coe v14) (coe v15)
                         (coe
                            MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124 (coe v16) (coe v17)
                            (coe v18) (coe v19)))))
                (coe v22) (coe v24))
      else coe
             MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound.C_m'45'op_1386 v22
             v23
             (d_flP_2488
                (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
                (coe v20) (coe v21)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
                      (coe
                         du_s_2692 (coe v14) (coe v15) (coe v16) (coe v17) (coe v18)
                         (coe v19))))
                (coe v22) (coe v24))
