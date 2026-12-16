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

module MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.ChainFree._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.body
d_body_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_body_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.blocks
d_blocks_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_blocks_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.entry
d_entry_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_entry_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.frame
d_frame_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_frame_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.name
d_name_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.retw
d_retw_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 -> Integer
d_retw_260 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree.freesK
d_freesK_316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freesK_316 ~v0 v1 = du_freesK_316 v1
du_freesK_316 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freesK_316 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> let v3 = coe du_freesK_316 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                       (coe du_freesK_316 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.badK
d_badK_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
d_badK_344 ~v0 v1 = du_badK_344 v1
du_badK_344 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Bool
du_badK_344 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> let v3 = coe du_badK_344 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v4 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.loadOf
d_loadOf_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Maybe Integer
d_loadOf_398 ~v0 v1 v2 = du_loadOf_398 v1 v2
du_loadOf_398 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> Maybe Integer
du_loadOf_398 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v2 v3
        -> let v4 = coe du_loadOf_398 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v5 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v6) (coe v0))
                          (coe
                             eqInt (coe v7)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3706)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                       (coe du_loadOf_398 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.jmpOf
d_jmpOf_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jmpOf_440 ~v0 v1 = du_jmpOf_440 v1
du_jmpOf_440 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jmpOf_440 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe du_jmpOf_440 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.Br
d_Br_462 a0 = ()
data T_Br_462
  = C_br_464 Integer Integer [Integer] Integer [Integer]
-- Once.LinCore.VCode.Compile.ChainFree.brtOf
d_brtOf_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe T_Br_462
d_brtOf_466 ~v0 v1 = du_brtOf_466 v1
du_brtOf_466 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe T_Br_462
du_brtOf_466 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe du_brtOf_466 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_br_464 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.argAt
d_argAt_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Maybe Integer
d_argAt_488 ~v0 v1 v2 v3 = du_argAt_488 v1 v2 v3
du_argAt_488 :: [Integer] -> [Integer] -> Integer -> Maybe Integer
du_argAt_488 v0 v1 v2
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_argAt_488 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsC
d_refsC_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
d_refsC_510 ~v0 v1 = du_refsC_510 v1
du_refsC_510 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 -> [Integer]
du_refsC_510 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> coe du_refsC_510 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.countL
d_countL_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countL_532 ~v0 v1 v2 = du_countL_532 v1 v2
du_countL_532 :: Integer -> [Integer] -> Integer
du_countL_532 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                addInt (coe (1 :: Integer)) (coe du_countL_532 (coe v0) (coe v3)))
             (coe du_countL_532 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsTo
d_refsTo_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Integer
d_refsTo_542 ~v0 v1 v2 v3 = du_refsTo_542 v1 v2 v3
du_refsTo_542 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] -> Integer
du_refsTo_542 v0 v1 v2
  = coe
      du_countL_532 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_refsC_510 (coe v1))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v3 ->
                  coe
                    du_refsC_510
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v3))))
            (coe v2)))
-- Once.LinCore.VCode.Compile.ChainFree.preI
d_preI_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_preI_552 ~v0 v1 v2 = du_preI_552 v1 v2
du_preI_552 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_preI_552 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v2)
             (coe du_preI_552 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.redir
d_redir_562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_redir_562 ~v0 v1 v2 = du_redir_562 v1 v2
du_redir_562 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_redir_562 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v2)
             (coe du_redir_562 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 (coe v2) (coe v0)
             (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.updAt
d_updAt_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
d_updAt_594 ~v0 v1 v2 v3 = du_updAt_594 v1 v2 v3
du_updAt_594 ::
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190]
du_updAt_594 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v0 of
             0 -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1 v3) (coe v4)
             _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
                  coe
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                       (coe du_updAt_594 (coe v5) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.onBody
d_onBody_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190
d_onBody_614 ~v0 v1 v2 = du_onBody_614 v1 v2
du_onBody_614 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190
du_onBody_614 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v1)))
-- Once.LinCore.VCode.Compile.ChainFree.keepL
d_keepL_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_keepL_620 ~v0 v1 v2 v3 = du_keepL_620 v1 v2 v3
du_keepL_620 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_keepL_620 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v3)
                     (coe du_keepL_620 (coe v0) (coe v1) (coe v4)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v6) (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0) (coe v1))
                          (coe du_keepL_620 (coe v0) (coe v1) (coe v4)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v3)
                          (coe du_keepL_620 (coe v0) (coe v1) (coe v4)))
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v3 v4 v5 v6 v7
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.sinkI
d_sinkI_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_sinkI_672 ~v0 v1 v2 v3 = du_sinkI_672 v1 v2 v3
du_sinkI_672 ::
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_sinkI_672 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_specT_1376
         (coe v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_330
                  (coe v2)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8744'__30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v0
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                     (coe v2)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_306 v1
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_332
                     (coe v2))))))
-- Once.LinCore.VCode.Compile.ChainFree.sinkL
d_sinkL_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_sinkL_680 ~v0 v1 v2 v3 v4 = du_sinkL_680 v1 v2 v3 v4
du_sinkL_680 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_sinkL_680 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v1)
                 (coe v2))
              (coe v3) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_sinkI_672 (coe v0) (coe v1) (coe v5))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v5)
                   (coe du_sinkL_680 (coe v0) (coe v1) (coe v2) (coe v6)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0) (coe v1)
                      (coe v2))
                   (coe v3))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.sinkLs
d_sinkLs_700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_sinkLs_700 ~v0 v1 = du_sinkLs_700 v1
du_sinkLs_700 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_sinkLs_700 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v1)
                     (coe du_sinkLs_700 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v4 v5 v6
                  -> coe
                       du_sinkL_680 (coe v4) (coe v5) (coe v6)
                       (coe du_sinkLs_700 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 v1 v2 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v1 v2 v3 v4 v5
        -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_184 v1 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_186 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.atEnd
d_atEnd_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
d_atEnd_730 ~v0 v1 v2 = du_atEnd_730 v1 v2
du_atEnd_730 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166
du_atEnd_730 v0 v1
  = let v2 = coe du_preI_552 (coe v0) (coe v1) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170 (coe v3)
                (coe du_atEnd_730 (coe v0) (coe v4))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.ChainFree.Way
d_Way_742 a0 = ()
data T_Way_742 = C_entryW_744 | C_blockW_746 Integer
-- Once.LinCore.VCode.Compile.ChainFree.atWay
d_atWay_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  T_Way_742 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_atWay_748 ~v0 v1 = du_atWay_748 v1
du_atWay_748 ::
  T_Way_742 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_atWay_748 v0
  = case coe v0 of
      C_entryW_744
        -> coe
             (\ v1 v2 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v2))
                  (coe
                     v1 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v2)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v2)))
      C_blockW_746 v1
        -> coe
             (\ v2 v3 ->
                coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v3))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v3))
                  (coe
                     du_updAt_594 (coe v1) (coe du_onBody_614 (coe v2))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v3)))
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.rewrite′
d_rewrite'8242'_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  T_Way_742 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_rewrite'8242'_760 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_rewrite'8242'_760 v1 v2 v3 v4 v5 v6 v7
du_rewrite'8242'_760 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  T_Way_742 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_rewrite'8242'_760 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_atWay_748 v1
      (coe
         du_atEnd_730
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1962
                     (coe v0)))
               (coe v4))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_234
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_222 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_224 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_226 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe
               du_updAt_594 (coe v3)
               (coe
                  du_onBody_614
                  (coe
                     du_redir_562
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))))
               (coe
                  du_updAt_594 (coe v2)
                  (coe
                     du_onBody_614
                     (coe
                        (\ v7 ->
                           coe
                             du_sinkLs_700
                             (coe
                                du_keepL_620
                                (coe
                                   addInt (coe (2 :: Integer))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1962
                                      (coe v0)))
                                (coe v4) (coe v7)))))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_202
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__170
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1962
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1962
                              (coe v0)))
                        (coe v5))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_174 (coe v6)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_232 (coe v0)))
-- Once.LinCore.VCode.Compile.ChainFree.passes
d_passes_788 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_passes_788 ~v0 v1 v2 = du_passes_788 v1 v2
du_passes_788 :: Integer -> Maybe Integer -> Bool
du_passes_788 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.wayOK
d_wayOK_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer -> Integer -> [Integer] -> Maybe T_Br_462 -> Bool
d_wayOK_796 ~v0 v1 v2 v3 v4 v5 = du_wayOK_796 v1 v2 v3 v4 v5
du_wayOK_796 ::
  Integer ->
  Integer -> Integer -> [Integer] -> Maybe T_Br_462 -> Bool
du_wayOK_796 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v4 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
           -> case coe v6 of
                C_br_464 v7 v8 v9 v10 v11
                  -> case coe v9 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe eqInt (coe v7) (coe v0))
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                 (coe eqInt (coe v8) (coe v1))
                                 (coe
                                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                    (coe eqInt (coe v10) (coe v2))
                                    (coe
                                       du_passes_788 (coe v0)
                                       (coe du_argAt_488 (coe v3) (coe v11) (coe v0)))))
                       _ -> coe v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.ChainFree.wayIn
d_wayIn_824 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Maybe T_Way_742
d_wayIn_824 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_wayIn_824 v1 v2 v3 v4 v5 v6 v7
du_wayIn_824 ::
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Maybe T_Way_742
du_wayIn_824 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22 (coe eqInt (coe v5) (coe v0)))
                (coe
                   du_wayOK_796 (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe
                      du_brtOf_466
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v7)))))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe C_blockW_746 (coe v5)))
             (coe
                du_wayIn_824 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.way
d_way_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer -> Integer -> Integer -> [Integer] -> Maybe T_Way_742
d_way_854 ~v0 v1 v2 v3 v4 v5 v6 = du_way_854 v1 v2 v3 v4 v5 v6
du_way_854 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer -> Integer -> Integer -> [Integer] -> Maybe T_Way_742
du_way_854 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_wayOK_796 (coe v2) (coe v3) (coe v4) (coe v5)
         (coe
            du_brtOf_466
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v0))))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe C_entryW_744))
      (coe
         du_wayIn_824 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
-- Once.LinCore.VCode.Compile.ChainFree.rewriteW
d_rewriteW_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe T_Way_742 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_rewriteW_868 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_rewriteW_868 v1 v2 v3 v4 v5 v6 v7
du_rewriteW_868 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe T_Way_742 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_rewriteW_868 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                du_rewrite'8242'_760 (coe v0) (coe v7) (coe v1) (coe v2) (coe v3)
                (coe v4) (coe v5))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.psOf
d_psOf_896 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  [Integer]
d_psOf_896 ~v0 v1 = du_psOf_896 v1
du_psOf_896 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  [Integer]
du_psOf_896 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.hdr
d_hdr_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_hdr_900 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_hdr_900 v1 v2 v3 v4 v5 v6 v7 v8
du_hdr_900 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_hdr_900 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v9 v10 v11 v12 v13
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_wayOK_796 (coe v3) (coe v5) (coe v0) (coe v6)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe C_br_464 (coe v9) (coe v10) (coe v11) (coe v12) (coe v13))))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt
                         (coe
                            du_refsTo_542 (coe v1)
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v2))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
                         (coe (1 :: Integer)))
                      (coe
                         eqInt
                         (coe
                            du_refsTo_542 (coe v0)
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_228 (coe v2))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2)))
                         (coe (2 :: Integer)))))
                (coe
                   du_rewriteW_868 (coe v2) (coe v0) (coe v1) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      du_way_854 (coe v2) (coe v1) (coe v3) (coe v5) (coe v0) (coe v6)))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
         _ -> coe v8)
-- Once.LinCore.VCode.Compile.ChainFree.hdrX
d_hdrX_942 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_hdrX_942 ~v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_hdrX_942 v1 v2 v3 v4 v5 v7
du_hdrX_942 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_hdrX_942 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_182 v7 v8 v9 v10 v11
           -> coe
                du_hdr_900 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe
                   du_psOf_896
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_676
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v2))
                      (coe v0)))
                (coe v5)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.ChainFree.argOK
d_argOK_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_argOK_980 ~v0 v1 v2 = du_argOK_980 v1 v2
du_argOK_980 :: Integer -> Maybe Integer -> Bool
du_argOK_980 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.back
d_back_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_back_988 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_back_988 v1 v2 v3 v4 v5 v6 v7 v8
du_back_988 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_back_988 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_argOK_980 (coe v4)
                (coe
                   du_argAt_488
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_198 (coe v8))
                   (coe v6) (coe v2)))
             (coe
                du_hdrX_942 (coe v0) (coe v5) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand3
d_cand3_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_cand3_1020 ~v0 v1 v2 v3 v4 v5 v6
  = du_cand3_1020 v1 v2 v3 v4 v5 v6
du_cand3_1020 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_cand3_1020 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_back_988 (coe v1) (coe v0) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_676
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0))
                       (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand2
d_cand2_1046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_cand2_1046 ~v0 v1 v2 v3 v4 v5 v6
  = du_cand2_1046 v1 v2 v3 v4 v5 v6
du_cand2_1046 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_cand2_1046 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_cand3_1020 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
             (coe du_jmpOf_440 (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand1
d_cand1_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_cand1_1070 ~v0 v1 v2 v3 v4 = du_cand1_1070 v1 v2 v3 v4
du_cand1_1070 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_166 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_cand1_1070 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v3 of
         (:) v5 v6
           -> case coe v5 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                  -> case coe v6 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe du_badK_344 (coe v2))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              (coe
                                 du_cand2_1046 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                                 (coe du_loadOf_398 (coe v7) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.orM
d_orM_1092 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_1092 ~v0 ~v1 v2 v3 = du_orM_1092 v2 v3
du_orM_1092 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_1092 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.firstC
d_firstC_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_firstC_1100 ~v0 v1 v2 v3 = du_firstC_1100 v1 v2 v3
du_firstC_1100 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_190] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_firstC_1100 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             du_orM_1092
             (coe
                du_cand1_1070 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v3))
                (coe
                   du_freesK_316
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_200 (coe v3))))
             (coe
                du_firstC_1100 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.pickF
d_pickF_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_pickF_1114 ~v0 v1 v2 = du_pickF_1114 v1 v2
du_pickF_1114 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_pickF_1114 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.chainF
d_chainF_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
d_chainF_1122 ~v0 v1 = du_chainF_1122 v1
du_chainF_1122 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_206
du_chainF_1122 v0
  = coe
      du_pickF_1114 (coe v0)
      (coe
         du_firstC_1100 (coe v0) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_230 (coe v0)))
