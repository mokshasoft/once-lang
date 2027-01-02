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

module MAlonzo.Code.Once.LinCore.VCode.Check.Program where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.Properties
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Soundness
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FramedForms
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.High
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.FramedTwin
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.Vop
import qualified MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.LinCore.VCode.Check.Program._.Fam
d_Fam_20 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Check.Program._.nameF
d_nameF_28 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Lower.T_Fam_798 ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameF_28 ~v0 ~v1 ~v2 ~v3 = du_nameF_28
du_nameF_28 ::
  MAlonzo.Code.Once.LinCore.Lower.T_Fam_798 ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameF_28 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameF_808
-- Once.LinCore.VCode.Check.Program._.nameOf
d_nameOf_30 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameOf_30 ~v0 ~v1 ~v2 ~v3 = du_nameOf_30
du_nameOf_30 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameOf_30 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814
-- Once.LinCore.VCode.Check.Program._.VFun
d_VFun_52 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Check.Program._.VIns
d_VIns_56 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Check.Program._.VFun.arms
d_arms_304 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_304 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Check.Program._.VFun.blocks
d_blocks_306 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_306 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Check.Program._.VFun.entry
d_entry_308 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_308 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Check.Program._.VFun.frame
d_frame_310 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_310 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Check.Program._.VFun.name
d_name_312 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_312 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Check.Program._.VFun.params
d_params_314 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_314 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Check.Program._.VFun.retw
d_retw_316 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_316 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Check.Program._.allIF
d_allIF_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_allIF_374 ~v0 ~v1 ~v2 ~v3 = du_allIF_374
du_allIF_374 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_allIF_374
  = coe MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
-- Once.LinCore.VCode.Check.Program._.callsF
d_callsF_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_callsF_378 ~v0 ~v1 ~v2 ~v3 = du_callsF_378
du_callsF_378 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_callsF_378
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callsF_1658
-- Once.LinCore.VCode.Check.Program._.retF
d_retF_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_retF_382 ~v0 ~v1 ~v2 ~v3 = du_retF_382
du_retF_382 ::
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_retF_382
  = coe MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_retF_1350
-- Once.LinCore.VCode.Check.Program._.targetsF
d_targetsF_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_targetsF_384 ~v0 ~v1 ~v2 ~v3 = du_targetsF_384
du_targetsF_384 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_targetsF_384
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_targetsF_1154
-- Once.LinCore.VCode.Check.Program._.Valid.validF
d_validF_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_validF_392 v0 ~v1 ~v2 ~v3 = du_validF_392 v0
du_validF_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_validF_392 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.d_validF_2080
      (coe v0)
-- Once.LinCore.VCode.Check.Program._.AllC
d_AllC_438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_AllC_438 = erased
-- Once.LinCore.VCode.Check.Program._.AllF
d_AllF_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_AllF_440 = erased
-- Once.LinCore.VCode.Check.Program._.Made
d_Made_444 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Check.Program._.Made.code
d_code_452 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.T_Made_728 ->
  AgdaAny
d_code_452 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_code_744
      (coe v0)
-- Once.LinCore.VCode.Check.Program._.Made.size
d_size_454 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.T_Made_728 ->
  AgdaAny
d_size_454 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
      (coe v0)
-- Once.LinCore.VCode.Check.Program._.Made.tag
d_tag_456 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.T_Made_728 ->
  AgdaAny
d_tag_456 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_tag_742
      (coe v0)
-- Once.LinCore.VCode.Check.Program.P._.validF
d_validF_480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_validF_480 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 ~v11
  = du_validF_480 v0 v4 v5 v6 v7
du_validF_480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_validF_480 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.d_validF_2080
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Check.Program.P._.pushOK
d_pushOK_484 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pushOK_484 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_pushOK_484
du_pushOK_484 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pushOK_484
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_pushOK_1832
-- Once.LinCore.VCode.Check.Program.P._.vopI
d_vopI_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_vopI_486 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_vopI_486
du_vopI_486 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_vopI_486
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopI_1758
-- Once.LinCore.VCode.Check.Program.P._.vopP
d_vopP_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_vopP_488 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_vopP_488
du_vopP_488 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_vopP_488
  = coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopP_1828
-- Once.LinCore.VCode.Check.Program.P._.CovF
d_CovF_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_CovF_492 = erased
-- Once.LinCore.VCode.Check.Program.P._.FramedF
d_FramedF_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_FramedF_494 = erased
-- Once.LinCore.VCode.Check.Program.P._.bufOf
d_bufOf_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_502 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_bufOf_502
du_bufOf_502 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_502
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufOf_2444
-- Once.LinCore.VCode.Check.Program.P._.usesF
d_usesF_504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_usesF_504 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_usesF_504
du_usesF_504 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
du_usesF_504
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_usesF_946
-- Once.LinCore.VCode.Check.Program.P._.InFun.bodyC
d_bodyC_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_bodyC_522 v0 ~v1 ~v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_bodyC_522 v0 v4 v5 v6
du_bodyC_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_bodyC_522 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bodyC_2408 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Check.Program.P._.bareAt
d_bareAt_692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_bareAt_692 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 ~v11
  = du_bareAt_692 v0 v4 v5 v6 v7
du_bareAt_692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_bareAt_692 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bareAt_3064 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Check.Program.P._.colOf
d_colOf_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
d_colOf_694 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 ~v11
  = du_colOf_694 v0 v4 v5 v6 v7
du_colOf_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer -> Integer
du_colOf_694 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_colOf_3094 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Check.Program.P._.regFramed
d_regFramed_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_regFramed_696 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 ~v11
  = du_regFramed_696 v0 v4 v5 v6 v7
du_regFramed_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_regFramed_696 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Check.Program.P._.bare
d_bare_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_bare_700 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11
  = du_bare_700 v0 v4 v5 v6 v7 v8
du_bare_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_bare_700 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bare_3168 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Check.Program.P._.frOf
d_frOf_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frOf_702 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11
  = du_frOf_702 v0 v4 v5 v6 v7 v8
du_frOf_702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_frOf_702 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_frOf_3172 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Check.Program.P.framedOK
d_framedOK_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_framedOK_704 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_framedOK_704 v0 v3 v4 v5 v6 v7 v8 v12
du_framedOK_704 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_framedOK_704 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
         (coe v0) (coe v2) (coe v3) (coe v4) (coe v5) (coe v7))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.FramedForms.du_framedB_368
            (coe v7))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe ltInt (coe (1 :: Integer)) (coe v3))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Emit.FramedTwin.du_bodyB_538
               (coe v1) (coe v3) (coe v4)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_frOf_3172 (coe v0)
                  (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bodyC_2408 (coe v0)
                  (coe v2) (coe v3) (coe v4)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufOf_2444
                     (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_frOf_3172 (coe v0)
                     (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_colOf_3094 (coe v0)
                     (coe v2) (coe v3) (coe v4) (coe v5) (coe v7))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_usesF_946 (coe v7))
                  (coe v7)))))
-- Once.LinCore.VCode.Check.Program.P.cv₀
d_cv'8320'_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_cv'8320'_706 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               v12
  = du_cv'8320'_706 v12
du_cv'8320'_706 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_cv'8320'_706 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
      (coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopI_1758)
      (coe v0)
-- Once.LinCore.VCode.Check.Program.P.cvPush
d_cvPush_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_cvPush_708 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_cvPush_708 v0 v3 v4 v5 v6 v7 v8 v12
du_cvPush_708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_cvPush_708 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         v6 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v7)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bareAt_3064 (coe v0)
               (coe v2) (coe v3) (coe v4) (coe v5) (coe v7))
            (coe
               du_framedOK_704 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
               (coe v5) (coe v6) (coe v7)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
               (coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopP_1828)
               (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_pushOK_1832
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v7)))
               (coe v7))))
-- Once.LinCore.VCode.Check.Program.P.cvP
d_cvP_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_cvP_710 v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8 ~v9 ~v10 ~v11 v12
  = du_cvP_710 v0 v3 v4 v5 v6 v7 v8 v12
du_cvP_710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_cvP_710 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe du_cv'8320'_706 (coe v7))
      (coe
         du_cvPush_708 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7))
-- Once.LinCore.VCode.Check.Program.P.FunIs
d_FunIs_724 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
newtype T_FunIs_724
  = C_fun'45'is_750 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
-- Once.LinCore.VCode.Check.Program.P.FunIs.valid
d_valid_740 ::
  T_FunIs_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_valid_740 = erased
-- Once.LinCore.VCode.Check.Program.P.FunIs.covered
d_covered_742 ::
  T_FunIs_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_covered_742 = erased
-- Once.LinCore.VCode.Check.Program.P.FunIs.calls
d_calls_744 ::
  T_FunIs_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_calls_744 = erased
-- Once.LinCore.VCode.Check.Program.P.FunIs.targets
d_targets_746 ::
  T_FunIs_724 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_targets_746 = erased
-- Once.LinCore.VCode.Check.Program.P.FunIs.mades
d_mades_748 ::
  T_FunIs_724 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_mades_748 v0
  = case coe v0 of
      C_fun'45'is_750 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.Named
d_Named_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_Named_752 = erased
-- Once.LinCore.VCode.Check.Program.P.ProgOK
d_ProgOK_762 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
data T_ProgOK_762
  = C_prog'45'ok_822 T_FunIs_724
                     MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                     MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                     MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                     MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                     MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Once.LinCore.VCode.Check.Program.P.ProgOK.main-is
d_main'45'is_794 :: T_ProgOK_762 -> T_FunIs_724
d_main'45'is_794 v0
  = case coe v0 of
      C_prog'45'ok_822 v1 v2 v3 v4 v5 v10 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.ProgOK.funs-are
d_funs'45'are_796 ::
  T_ProgOK_762 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_funs'45'are_796 v0
  = case coe v0 of
      C_prog'45'ok_822 v1 v2 v3 v4 v5 v10 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.ProgOK.main-named
d_main'45'named_800 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_main'45'named_800 v0
  = case coe v0 of
      C_prog'45'ok_822 v1 v2 v3 v4 v5 v10 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.ProgOK.funs-named
d_funs'45'named_802 ::
  T_ProgOK_762 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_funs'45'named_802 v0
  = case coe v0 of
      C_prog'45'ok_822 v1 v2 v3 v4 v5 v10 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.ProgOK.apart
d_apart_804 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_apart_804 v0
  = case coe v0 of
      C_prog'45'ok_822 v1 v2 v3 v4 v5 v10 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.ProgOK.main-params
d_main'45'params_806 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_main'45'params_806 = erased
-- Once.LinCore.VCode.Check.Program.P.ProgOK.main-stays
d_main'45'stays_808 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_main'45'stays_808 = erased
-- Once.LinCore.VCode.Check.Program.P.ProgOK.main-retw
d_main'45'retw_810 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_main'45'retw_810 = erased
-- Once.LinCore.VCode.Check.Program.P.ProgOK.main-plain
d_main'45'plain_812 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_main'45'plain_812 = erased
-- Once.LinCore.VCode.Check.Program.P.ProgOK.funs-retw
d_funs'45'retw_816 ::
  T_ProgOK_762 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_funs'45'retw_816 v0
  = case coe v0 of
      C_prog'45'ok_822 v1 v2 v3 v4 v5 v10 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.ProgOK.free-ok
d_free'45'ok_818 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_free'45'ok_818 = erased
-- Once.LinCore.VCode.Check.Program.P.ProgOK.held
d_held_820 ::
  T_ProgOK_762 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_held_820 = erased
-- Once.LinCore.VCode.Check.Program.P.widenF
d_widenF_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 -> T_FunIs_724
d_widenF_826 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             v13
  = du_widenF_826 v13
du_widenF_826 :: T_FunIs_724 -> T_FunIs_724
du_widenF_826 v0 = coe C_fun'45'is_750 (d_mades_748 (coe v0))
-- Once.LinCore.VCode.Check.Program.P.in-push
d_in'45'push_836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'45'push_836 = erased
-- Once.LinCore.VCode.Check.Program.P.∧₁
d_'8743''8321'_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8321'_850 = erased
-- Once.LinCore.VCode.Check.Program.P.∧₂
d_'8743''8322'_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_856 = erased
-- Once.LinCore.VCode.Check.Program.P.∨⁻
d_'8744''8315'_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_'8744''8315'_864 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 v12 ~v13 v14
  = du_'8744''8315'_864 v12 v14
du_'8744''8315'_864 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_'8744''8315'_864 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v1)
-- Once.LinCore.VCode.Check.Program.P.by-vop
d_by'45'vop_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
d_by'45'vop_872 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 v13 v14 v15
  = du_by'45'vop_872 v13 v14 v15
du_by'45'vop_872 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
du_by'45'vop_872 v0 v1 v2
  = coe
      du_go_888
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_allIF_1866
         (coe MAlonzo.Code.Once.LinCore.VCode.Emit.Vop.du_vopI_1758)
         (coe v0))
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Check.Program.P._.go
d_go_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  () ->
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
d_go_888 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
         ~v13 ~v14 ~v15 ~v16 v17 v18 v19
  = du_go_888 v17 v18 v19
du_go_888 ::
  Bool ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny
du_go_888 v0 v1 v2
  = if coe v0 then coe v1 erased else coe v2 erased
-- Once.LinCore.VCode.Check.Program.P.push-free
d_push'45'free_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_push'45'free_900 = erased
-- Once.LinCore.VCode.Check.Program.P.push-vop
d_push'45'vop_906 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_push'45'vop_906 = erased
-- Once.LinCore.VCode.Check.Program.P.push-own
d_push'45'own_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_push'45'own_914 = erased
-- Once.LinCore.VCode.Check.Program.P.push-form
d_push'45'form_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_push'45'form_922 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 ~v11 v12
                   ~v13
  = du_push'45'form_922 v0 v4 v5 v6 v7 v12
du_push'45'form_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_push'45'form_922 v0 v1 v2 v3 v4 v5
  = coe
      du_'8744''8315'_864
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_bareAt_3064 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      erased
-- Once.LinCore.VCode.Check.Program.P.framed-is
d_framed'45'is_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_framed'45'is_930 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                   ~v11 ~v12 ~v13
  = du_framed'45'is_930
du_framed'45'is_930 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_framed'45'is_930
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
            (coe (1 :: Integer))))
-- Once.LinCore.VCode.Check.Program.P.covF
d_covF_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_covF_938 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 ~v11 v12 ~v13
  = du_covF_938 v0 v4 v5 v6 v7 v12
du_covF_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_covF_938 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_by'45'vop_872 (coe v5) erased erased)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe
            (\ v6 ->
               coe
                 du_form_948
                 (coe
                    du_push'45'form_922 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v5))))
         erased)
-- Once.LinCore.VCode.Check.Program.P._.form
d_form_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_form_948 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 v15
  = du_form_948 v15
du_form_948 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_form_948 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe du_framed'45'is_930)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P._._.both
d_both_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_both_962 = erased
-- Once.LinCore.VCode.Check.Program.P.checkedF
d_checkedF_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_checkedF_978 = erased
-- Once.LinCore.VCode.Check.Program.P._.unframed
d_unframed_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_unframed_990 = erased
-- Once.LinCore.VCode.Check.Program.P._._.t≢f
d_t'8802'f_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_998 = erased
-- Once.LinCore.VCode.Check.Program.P._.form
d_form_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_FunIs_724 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_form_1000 = erased
-- Once.LinCore.VCode.Check.Program.P.widen
d_widen_1010 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_ProgOK_762 -> T_ProgOK_762
d_widen_1010 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
  = du_widen_1010 v11 v12
du_widen_1010 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_ProgOK_762 -> T_ProgOK_762
du_widen_1010 v0 v1
  = coe
      C_prog'45'ok_822
      (coe du_widenF_826 (coe d_main'45'is_794 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (\ v2 v3 -> coe du_widenF_826 v3) (coe v0)
         (coe d_funs'45'are_796 (coe v1)))
      (d_main'45'named_800 (coe v1)) (d_funs'45'named_802 (coe v1))
      (d_apart_804 (coe v1)) (d_funs'45'retw_816 (coe v1))
-- Once.LinCore.VCode.Check.Program.P.is-true?
d_is'45'true'63'_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_is'45'true'63'_1016 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                      ~v11 v12
  = du_is'45'true'63'_1016 v12
du_is'45'true'63'_1016 ::
  Bool -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_is'45'true'63'_1016 v0
  = coe
      MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
-- Once.LinCore.VCode.Check.Program.P.tag?
d_tag'63'_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_tag'63'_1022 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               v12
  = du_tag'63'_1022 v12
du_tag'63'_1022 ::
  Integer -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_tag'63'_1022 v0
  = case coe v0 of
      0 -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      1 -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      _ -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
-- Once.LinCore.VCode.Check.Program.P.found?
d_found'63'_1028 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_found'63'_1028 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                 v12
  = du_found'63'_1028 v12
du_found'63'_1028 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_found'63'_1028 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.made?
d_made'63'_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_made'63'_1034 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                v12
  = du_made'63'_1034 v11 v12
du_made'63'_1034 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_made'63'_1034 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v4) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v4)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v4) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v4)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v4)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_tag_742
                     (coe v4)))
             (coe du_tag'63'_1022 (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v4)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_code_744
                     (coe v4)))
             (coe
                du_found'63'_1028
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_lookupF_1266
                   (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v5 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v5) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v5 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v5)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v4) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v4)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v4) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v4)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v4) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v4)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
             (coe
                (\ v4 ->
                   coe
                     MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                     (coe v4) (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                     (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
             (coe
                (\ v4 ->
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.d_size_740
                     (coe v4)))
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8804''63'__2920
                (coe (1 :: Integer)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields.C_made_746
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.allC?
d_allC'63'_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_allC'63'_1098 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 v13 v14
  = du_allC'63'_1098 v13 v14
du_allC'63'_1098 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_allC'63'_1098 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
             (coe v0 v2) (coe du_allC'63'_1098 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.allF?
d_allF'63'_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_allF'63'_1136 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                ~v12 v13 v14
  = du_allF'63'_1136 v13 v14
du_allF'63'_1136 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_allF'63'_1136 v0 v1
  = coe
      MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
      (coe
         du_allC'63'_1098 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
         (coe
            (\ v2 ->
               coe
                 du_allC'63'_1098 (coe v0)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
-- Once.LinCore.VCode.Check.Program.P.fun?
d_fun'63'_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_fun'63'_1148 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 v11 v12 v13
  = du_fun'63'_1148 v0 v4 v5 v6 v7 v11 v12 v13
du_fun'63'_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_fun'63'_1148 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
      (coe
         (\ v8 ->
            case coe v8 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                -> case coe v10 of
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                       -> case coe v12 of
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                              -> case coe v14 of
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
                                     -> coe C_fun'45'is_750 v16
                                   _ -> MAlonzo.RTE.mazUnreachableError
                            _ -> MAlonzo.RTE.mazUnreachableError
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         (\ v8 ->
            case coe v8 of
              C_fun'45'is_750 v13
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v13))))
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
         (coe
            du_is'45'true'63'_1016
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.d_validF_2080
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)))
         (coe
            MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
            (coe du_is'45'true'63'_1016 (coe v6 v7))
            (coe
               MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
               (coe
                  du_is'45'true'63'_1016
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callsF_1658
                     (coe v5) (coe v7)))
               (coe
                  MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                  (coe
                     du_is'45'true'63'_1016
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_targetsF_1154
                        (coe v7)))
                  (coe du_allF'63'_1136 (coe du_made'63'_1034 (coe v5)) (coe v7))))))
-- Once.LinCore.VCode.Check.Program.P.fam?
d_fam'63'_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_fam'63'_1184 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
               v12 v13
  = du_fam'63'_1184 v12 v13
du_fam'63'_1184 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_fam'63'_1184 v0 v1
  = coe
      MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe MAlonzo.Code.Once.LinCore.Lower.C_fam'45'b_800) (coe v3)
              MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
                -> case coe v3 of
                     MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v4
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Once.LinCore.Lower.C_fam'45'r_802) (coe v4)
                     MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v4
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Once.LinCore.Lower.C_fam'45'a_804) (coe v4)
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         (\ v2 ->
            case coe v2 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
                -> case coe v3 of
                     MAlonzo.Code.Once.LinCore.Lower.C_fam'45'b_800
                       -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v4)
                     MAlonzo.Code.Once.LinCore.Lower.C_fam'45'r_802
                       -> coe
                            MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                            (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe v4))
                     MAlonzo.Code.Once.LinCore.Lower.C_fam'45'a_804
                       -> coe
                            MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                            (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v4))
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'8846''45'dec__96
         (coe
            MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v0)
            (coe
               MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
               (coe
                  MAlonzo.Code.Once.LinCore.Lower.du_nameF_808
                  (coe MAlonzo.Code.Once.LinCore.Lower.C_fam'45'b_800) (coe v1))))
         (coe
            MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'8846''45'dec__96
            (coe
               MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v0)
               (coe
                  MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                  (coe
                     MAlonzo.Code.Once.LinCore.Lower.du_nameF_808
                     (coe MAlonzo.Code.Once.LinCore.Lower.C_fam'45'r_802) (coe v1))))
            (coe
               MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94 (coe v0)
               (coe
                  MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                  (coe
                     MAlonzo.Code.Once.LinCore.Lower.du_nameF_808
                     (coe MAlonzo.Code.Once.LinCore.Lower.C_fam'45'a_804) (coe v1))))))
-- Once.LinCore.VCode.Check.Program.P.named?
d_named'63'_1208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_named'63'_1208 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
                 v12
  = du_named'63'_1208 v9 v12
du_named'63'_1208 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_named'63'_1208 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_anyUpTo'63'_6532
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'8846''45'dec__96
              (coe
                 du_fam'63'_1184
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
                 (coe v2))
              (coe
                 MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
                 (coe
                    MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24
                    (coe MAlonzo.Code.Once.LinCore.Lower.du_tl_826 (coe v2))))))
      (coe v0)
-- Once.LinCore.VCode.Check.Program.P.no-params?
d_no'45'params'63'_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [Integer] -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_no'45'params'63'_1216 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
                        ~v10 ~v11 v12
  = du_no'45'params'63'_1216 v12
du_no'45'params'63'_1216 ::
  [Integer] -> MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_no'45'params'63'_1216 v0
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
      (:) v1 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.apart?
d_apart'63'_1220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_apart'63'_1220 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                 v12
  = du_apart'63'_1220 v12
du_apart'63'_1220 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_apart'63'_1220 v0
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe
                MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      (:) v1 v2
        -> coe
             MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
             (coe
                MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
                (coe
                   (\ v3 ->
                      coe
                        MAlonzo.Code.Relation.Nullary.Decidable.Core.du_'172''63'_76
                        (coe
                           MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v3)))))
                (coe v2))
             (coe du_apart'63'_1220 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Check.Program.P.progOK?
d_progOK'63'_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_progOK'63'_1230 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = du_progOK'63'_1230 v0 v4 v5 v6 v7 v8 v9 v10 v11 v12
du_progOK'63'_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_progOK'63'_1230 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
      (coe
         (\ v10 ->
            case coe v10 of
              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                -> case coe v12 of
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                       -> case coe v14 of
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v15 v16
                              -> case coe v16 of
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v17 v18
                                     -> case coe v18 of
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v19 v20
                                            -> case coe v20 of
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v21 v22
                                                   -> case coe v22 of
                                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v23 v24
                                                          -> case coe v24 of
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v25 v26
                                                                 -> case coe v26 of
                                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v27 v28
                                                                        -> case coe v28 of
                                                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v29 v30
                                                                               -> coe
                                                                                    seq (coe v30)
                                                                                    (coe
                                                                                       C_prog'45'ok_822
                                                                                       v11 v13 v15
                                                                                       v17 v19 v29)
                                                                             _ -> MAlonzo.RTE.mazUnreachableError
                                                                      _ -> MAlonzo.RTE.mazUnreachableError
                                                               _ -> MAlonzo.RTE.mazUnreachableError
                                                        _ -> MAlonzo.RTE.mazUnreachableError
                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                          _ -> MAlonzo.RTE.mazUnreachableError
                                   _ -> MAlonzo.RTE.mazUnreachableError
                            _ -> MAlonzo.RTE.mazUnreachableError
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         (\ v10 ->
            case coe v10 of
              C_prog'45'ok_822 v11 v12 v13 v14 v15 v20
                -> coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v11)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                        (coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v13)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v14)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v15)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe v20)
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   erased erased))))))))))
              _ -> MAlonzo.RTE.mazUnreachableError))
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
         (coe
            du_fun'63'_1148 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v8) (coe v9) (coe v7))
         (coe
            MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
            (coe
               MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
               (coe
                  du_fun'63'_1148 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                  (coe v8) (coe v9))
               (coe v8))
            (coe
               MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
               (coe
                  MAlonzo.Code.Data.Nat.Properties.du_anyUpTo'63'_6532
                  (coe
                     (\ v10 ->
                        MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v7))
                          (coe
                             MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26
                             (coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814 v10))))
                  (coe v6))
               (coe
                  MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                  (coe
                     MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
                     (coe du_named'63'_1208 (coe v6)) (coe v8))
                  (coe
                     MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                     (coe
                        du_apart'63'_1220
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v7) (coe v8)))
                     (coe
                        MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                        (coe
                           du_no'45'params'63'_1216
                           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v7)))
                        (coe
                           MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                           (coe
                              du_is'45'true'63'_1016
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_retF_1350
                                 (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v7)))
                           (coe
                              MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                              (coe
                                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v7))
                                 (coe (0 :: Integer)))
                              (coe
                                 MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                 (coe
                                    MAlonzo.Code.Data.Bool.Properties.d__'8799'__3196
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
                                       (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7))
                                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                                 (coe
                                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                    (coe
                                       MAlonzo.Code.Data.List.Relation.Unary.All.du_all'63'_510
                                       (coe
                                          (\ v10 ->
                                             MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256
                                                  (coe v10))
                                               (coe (1 :: Integer))))
                                       (coe v8))
                                    (coe
                                       MAlonzo.Code.Relation.Nullary.Decidable.Core.du__'215''45'dec__84
                                       (coe
                                          du_is'45'true'63'_1016
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_valid_210
                                             (coe v5) (coe v7) (coe v8)))
                                       (coe
                                          du_is'45'true'63'_1016
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Compile.High.du_heldP_592
                                             (coe v2) (coe v3) (coe v4) (coe v7) (coe v8)
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_3186
                                                (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                                                (coe v5) (coe v7) (coe v8)))))))))))))))
