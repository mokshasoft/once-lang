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

module MAlonzo.Code.Once.LinCore.VCode.Compile.TailCall where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.TailCall._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.TailCall._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.TailCall._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.TailCall._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.TailCall._.VBlock.body
d_body_212 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_body_212 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VBlock.params
d_params_214 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> [AgdaAny]
d_params_214 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.blocks
d_blocks_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_blocks_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.entry
d_entry_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_entry_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.frame
d_frame_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_frame_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.name
d_name_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.retw
d_retw_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_retw_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall.eqL
d_eqL_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqL_282 ~v0 v1 v2 = du_eqL_282 v1 v2
du_eqL_282 :: [Integer] -> [Integer] -> Bool
du_eqL_282 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqL_282 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.retsN
d_retsN_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Bool
d_retsN_300 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v6 v7
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v8 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (case coe v7 of
                         []
                           -> coe
                                d_retsB_302 (coe v0) (coe v8) (coe v2) (coe v3)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_580
                                   (coe v2) (coe v6))
                         _ -> coe v5)
                _ -> coe v5
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v6
           -> coe du_eqL_282 (coe v6) (coe v3)
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.TailCall.retsB
d_retsB_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> Bool
d_retsB_302 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
           -> case coe v6 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170 v7 v8
                  -> case coe v7 of
                       [] -> coe d_retsN_300 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8)
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.TailCall.tailK
d_tailK_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_tailK_344 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v5 v6
        -> let v7
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v5)
                     (coe d_tailK_344 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)) in
           coe
             (case coe v5 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v8 v9 v10
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_208
                             (coe v1) (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v8)))
                          (coe
                             d_retsN_300 (coe v0) (coe (8 :: Integer)) (coe v3) (coe v10)
                             (coe v6)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 (coe v2) (coe v9))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v5)
                          (coe d_tailK_344 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)))
                _ -> coe v7)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v5 v6 -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v5 v6 v7 v8 v9
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v5 -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.hasT
d_hasT_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 -> Bool
d_hasT_410 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v4 v5
        -> let v6 = d_hasT_410 (coe v0) (coe v1) (coe v2) (coe v5) in
           coe
             (case coe v4 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v7 v8 v9
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_208
                             (coe v1) (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v7)))
                          (coe
                             d_retsN_300 (coe v0) (coe (8 :: Integer)) (coe v2) (coe v9)
                             (coe v5)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe d_hasT_410 (coe v0) (coe v1) (coe v2) (coe v5))
                _ -> coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v4 v5 v6 v7 v8
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.anyT
d_anyT_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158] -> Bool
d_anyT_464 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe d_hasT_410 (coe v0) (coe v1) (coe v2) (coe v3)
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                d_hasT_410 (coe v0) (coe v1) (coe v2)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v5)))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe d_anyT_464 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.rewriteT
d_rewriteT_482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_rewriteT_482 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_202
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v2 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v2))
                    (coe
                       d_tailK_344 (coe v0)
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v1))
                       (coe
                          MAlonzo.Code.Data.List.Base.du_length_268
                          (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1)))
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1))
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v2)))))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v1))
               (coe
                  d_tailK_344 (coe v0)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v1))
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v1))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v1))
-- Once.LinCore.VCode.Compile.TailCall.tailF
d_tailF_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_tailF_496 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_anyT_464 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v1)))
      (coe d_rewriteT_482 (coe v0) (coe v1)) (coe v1)
