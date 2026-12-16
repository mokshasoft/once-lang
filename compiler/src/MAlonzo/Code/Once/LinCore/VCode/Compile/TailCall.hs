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
d_body_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VBlock.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.blocks
d_blocks_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.entry
d_entry_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.frame
d_frame_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.name
d_name_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall._.VFun.retw
d_retw_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.TailCall.eqL
d_eqL_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqL_314 ~v0 v1 v2 = du_eqL_314 v1 v2
du_eqL_314 :: [Integer] -> [Integer] -> Bool
du_eqL_314 v0 v1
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
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqL_314 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.retsN
d_retsN_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_retsN_332 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v6 v7
           -> case coe v1 of
                _ | coe geqInt (coe v1) (coe (1 :: Integer)) ->
                    let v8 = subInt (coe v1) (coe (1 :: Integer)) in
                    coe
                      (coe
                         d_retsB_334 (coe v0) (coe v8) (coe v2) (coe v3) (coe v7)
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_676
                            (coe v2) (coe v6)))
                _ -> coe v5
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v6
           -> coe du_eqL_314 (coe v6) (coe v3)
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.TailCall.retsB
d_retsB_334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [Integer] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> Bool
d_retsB_334 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202 v7 v8
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe du_eqL_314 (coe v7) (coe v4))
                    (coe d_retsN_332 (coe v0) (coe v1) (coe v2) (coe v3) (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.tailK
d_tailK_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_tailK_382 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v5 v6
        -> let v7
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v5)
                     (coe d_tailK_382 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)) in
           coe
             (case coe v5 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v8 v9 v10
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_220
                             (coe v1) (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v8)))
                          (coe
                             d_retsN_332 (coe v0) (coe (8 :: Integer)) (coe v3) (coe v10)
                             (coe v6)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v2) (coe v9))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v5)
                          (coe d_tailK_382 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6)))
                _ -> coe v7)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v5 v6 -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v5 v6 v7 v8 v9
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v5 -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.hasT
d_hasT_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_hasT_448 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v4 v5
        -> let v6 = d_hasT_448 (coe v0) (coe v1) (coe v2) (coe v5) in
           coe
             (case coe v4 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v7 v8 v9
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_220
                             (coe v1) (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v7)))
                          (coe
                             d_retsN_332 (coe v0) (coe (8 :: Integer)) (coe v2) (coe v9)
                             (coe v5)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe d_hasT_448 (coe v0) (coe v1) (coe v2) (coe v5))
                _ -> coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v4 v5 v6 v7 v8
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.anyT
d_anyT_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Bool
d_anyT_502 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe d_hasT_448 (coe v0) (coe v1) (coe v2) (coe v3)
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                d_hasT_448 (coe v0) (coe v1) (coe v2)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v5)))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
             (coe d_anyT_502 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.TailCall.rewriteT
d_rewriteT_520 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_rewriteT_520 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v2 ->
                  coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v2))
                    (coe
                       d_tailK_382 (coe v0)
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v1))
                       (coe
                          MAlonzo.Code.Data.List.Base.du_length_268
                          (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v2)))))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v1))
               (coe
                  d_tailK_382 (coe v0)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v1))
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1))))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v1))
-- Once.LinCore.VCode.Compile.TailCall.tailF
d_tailF_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_tailF_534 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         d_anyT_502 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v1))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v1)))
      (coe d_rewriteT_520 (coe v0) (coe v1)) (coe v1)
