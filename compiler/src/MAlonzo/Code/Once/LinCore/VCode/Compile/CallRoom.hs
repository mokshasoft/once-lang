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

module MAlonzo.Code.Once.LinCore.VCode.Compile.CallRoom where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepth
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Compile.CallRoom._.Sig
d_Sig_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Compile.CallRoom._.Sig.info
d_info_28 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_28 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.Sig.sA
d_sA_30 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_30 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.Sig.sB
d_sB_32 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_32 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VBlock
d_VBlock_38 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Compile.CallRoom._.VCode
d_VCode_42 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Compile.CallRoom._.VFun
d_VFun_44 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Compile.CallRoom._.VIns
d_VIns_48 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Compile.CallRoom._.VBlock.body
d_body_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VBlock.params
d_params_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.arms
d_arms_296 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_296 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.blocks
d_blocks_298 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_298 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.entry
d_entry_300 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_300 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.frame
d_frame_302 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_302 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.name
d_name_304 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_304 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.params
d_params_306 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_306 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom._.VFun.retw
d_retw_308 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_308 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Compile.CallRoom.words
d_words_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Maybe Integer
d_words_792 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_words_792 v3 v4 v5 v6 v7 v8
du_words_792 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Maybe Integer
du_words_792 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quiet_2548 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe v4))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      (coe
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
         (coe
            MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
            (coe (\ v6 -> 0 :: Integer))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v5))))
-- Once.LinCore.VCode.Compile.CallRoom.owed
d_owed_806 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_owed_806 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_owed_806 v3 v4 v5 v6 v7 v8
du_owed_806 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
du_owed_806 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
           -> case coe v7 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v9 v10 v11
                  -> case coe v8 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v12 v13
                         -> case coe v12 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v14 v15 v16
                                -> coe
                                     du_words_792 (coe v0) (coe v2) (coe v3)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7))
                                     (coe v8) (coe v14)
                              _ -> coe v6
                       _ -> coe v6
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v9 v10 v11
                  -> let v12
                           = coe
                               du_words_792 (coe v0) (coe v2) (coe v3) (coe v4) (coe v5)
                               (coe v9) in
                     coe
                       (case coe v4 of
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                            -> case coe v13 of
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v14 v15 v16
                                   -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                                 _ -> coe v12
                          _ -> coe v12)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v9 v10 v11
                  -> coe v1
                _ -> coe v6
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.CallRoom.before
d_before_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_before_888 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_before_888 v4 v5
du_before_888 ::
  Maybe Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_before_888 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 (coe v2))
             (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.CallRoom.roomC
d_roomC_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_roomC_896 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_roomC_896 v3 v4 v5 v6 v7 v8
du_roomC_896 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_roomC_896 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
        -> coe
             du_before_888
             (coe
                du_owed_806 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v6)
                (coe
                   du_roomC_896 (coe v0) (coe v1) (coe v2) (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6)) (coe v7)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v6 v7 -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
        -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v6 -> coe v5
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.CallRoom.roomIf
d_roomIf_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_roomIf_958 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_roomIf_958 v3 v4 v5 v6 v7 v8
du_roomIf_958 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_roomIf_958 v0 v1 v2 v3 v4 v5
  = if coe v1
      then coe
             du_roomC_896 (coe v0) (coe v2) (coe v3) (coe v4)
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v5)
      else coe v5
-- Once.LinCore.VCode.Compile.CallRoom.roomBk
d_roomBk_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_roomBk_976 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_roomBk_976 v3 v4 v5 v6 v7 v8
du_roomBk_976 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_roomBk_976 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v6)
             (coe
                du_roomIf_958 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.CallRoom.roomAt
d_roomAt_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_roomAt_990 ~v0 ~v1 v2 v3 v4 v5 v6 v7 v8
  = du_roomAt_990 v2 v3 v4 v5 v6 v7 v8
du_roomAt_990 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Maybe Integer ->
  [Integer] ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_roomAt_990 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v6))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v6))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v6))
      (coe
         du_roomIf_958 (coe v1) (coe v2) (coe v3) (coe v4)
         (coe (\ v7 -> ltInt (coe v5 v7) (coe v0)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v6)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            du_roomBk_976 (coe v1) (coe v2) (coe v3) (coe v4)
            (coe (\ v7 -> ltInt (coe v5 v7) (coe v0))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v6)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v6))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v6))
-- Once.LinCore.VCode.Compile.CallRoom.selfRoom
d_selfRoom_1006 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool -> Integer -> Maybe Integer
d_selfRoom_1006 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_selfRoom_1006 v4 v5
du_selfRoom_1006 :: Bool -> Integer -> Maybe Integer
du_selfRoom_1006 v0 v1
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe addInt (coe (2 :: Integer)) (coe v1))
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.CallRoom.roomFn
d_roomFn_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_roomFn_1012 v0 v1 v2 v3 v4
  = coe
      du_roomAt_990 (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_pushesF_2604
         (coe v4))
      (coe
         du_selfRoom_1006
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
            (coe v0) (coe v1) (coe v2) (coe v3) (coe (\ v5 -> v2)) (coe v4))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_frOf_3172 (coe v0)
            (coe v1) (coe v2) (coe v3) (coe (\ v5 -> v2))
            (coe (\ v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
            (coe v4)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_usesF_946 (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_colOf_3094 (coe v0)
         (coe v1) (coe v2) (coe v3) (coe (\ v5 -> v2)) (coe v4))
      (coe v4)
