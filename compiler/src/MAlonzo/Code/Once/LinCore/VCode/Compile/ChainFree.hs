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
d_body_208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_body_208 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VBlock.params
d_params_210 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 -> [AgdaAny]
d_params_210 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.blocks
d_blocks_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_blocks_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.entry
d_entry_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_entry_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.frame
d_frame_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_frame_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.name
d_name_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree._.VFun.retw
d_retw_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_retw_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0)
-- Once.LinCore.VCode.Compile.ChainFree.freesK
d_freesK_272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_freesK_272 ~v0 v1 = du_freesK_272 v1
du_freesK_272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_freesK_272 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> let v3 = coe du_freesK_272 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v4 v5
                  -> coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v5))
                       (coe du_freesK_272 (coe v2))
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.badK
d_badK_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_badK_300 ~v0 v1 = du_badK_300 v1
du_badK_300 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
du_badK_300 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> let v3 = coe du_badK_300 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_106 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_116 v4 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_124 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.loadOf
d_loadOf_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Maybe Integer
d_loadOf_354 ~v0 v1 v2 = du_loadOf_354 v1 v2
du_loadOf_354 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Maybe Integer
du_loadOf_354 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> let v4 = coe du_loadOf_354 (coe v0) (coe v3) in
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
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3546)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                       (coe du_loadOf_354 (coe v0) (coe v3))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.jmpOf
d_jmpOf_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jmpOf_396 ~v0 v1 = du_jmpOf_396 v1
du_jmpOf_396 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jmpOf_396 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe du_jmpOf_396 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.Br
d_Br_418 a0 = ()
data T_Br_418
  = C_br_420 Integer Integer [Integer] Integer [Integer]
-- Once.LinCore.VCode.Compile.ChainFree.brtOf
d_brtOf_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe T_Br_418
d_brtOf_422 ~v0 v1 = du_brtOf_422 v1
du_brtOf_422 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe T_Br_418
du_brtOf_422 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe du_brtOf_422 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe C_br_420 (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.argAt
d_argAt_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Maybe Integer
d_argAt_444 ~v0 v1 v2 v3 = du_argAt_444 v1 v2 v3
du_argAt_444 :: [Integer] -> [Integer] -> Integer -> Maybe Integer
du_argAt_444 v0 v1 v2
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
                    (coe du_argAt_444 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsC
d_refsC_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
d_refsC_466 ~v0 v1 = du_refsC_466 v1
du_refsC_466 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
du_refsC_466 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe du_refsC_466 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.countL
d_countL_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countL_488 ~v0 v1 v2 = du_countL_488 v1 v2
du_countL_488 :: Integer -> [Integer] -> Integer
du_countL_488 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v2))
             (coe
                addInt (coe (1 :: Integer)) (coe du_countL_488 (coe v0) (coe v3)))
             (coe du_countL_488 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.refsTo
d_refsTo_498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Integer
d_refsTo_498 ~v0 v1 v2 v3 = du_refsTo_498 v1 v2 v3
du_refsTo_498 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> Integer
du_refsTo_498 v0 v1 v2
  = coe
      du_countL_488 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_refsC_466 (coe v1))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v3 ->
                  coe
                    du_refsC_466
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3))))
            (coe v2)))
-- Once.LinCore.VCode.Compile.ChainFree.preI
d_preI_508 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_preI_508 ~v0 v1 v2 = du_preI_508 v1 v2
du_preI_508 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_preI_508 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
             (coe du_preI_508 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.redir
d_redir_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_redir_518 ~v0 v1 v2 v3 = du_redir_518 v1 v2 v3
du_redir_518 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_redir_518 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v3)
             (coe du_redir_518 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v3 v4 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
        -> coe
             du_preI_508 (coe v1)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 (coe v3) (coe v0)
                (coe v5) (coe v6) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.unfree
d_unfree_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_unfree_560 ~v0 v1 v2 = du_unfree_560 v1 v2
du_unfree_560 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_unfree_560 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> let v4
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
                     (coe du_unfree_560 (coe v0) (coe v3)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v5) (coe v0)) (coe du_unfree_560 (coe v0) (coe v3))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
                          (coe du_unfree_560 (coe v0) (coe v3)))
                _ -> coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.updAt
d_updAt_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_updAt_600 ~v0 v1 v2 v3 = du_updAt_600 v1 v2 v3
du_updAt_600 ::
  Integer ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
du_updAt_600 v0 v1 v2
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
                       (coe du_updAt_600 (coe v5) (coe v1) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.onBody
d_onBody_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
d_onBody_620 ~v0 v1 v2 = du_onBody_620 v1 v2
du_onBody_620 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
du_onBody_620 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v1))
      (coe
         v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v1)))
-- Once.LinCore.VCode.Compile.ChainFree.rewrite′
d_rewrite'8242'_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_rewrite'8242'_626 ~v0 v1 v2 v3 v4 v5 v6
  = du_rewrite'8242'_626 v1 v2 v3 v4 v5 v6
du_rewrite'8242'_626 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_rewrite'8242'_626 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_196
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
      (coe
         du_redir_518
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34
               (coe
                  addInt (coe (1 :: Integer))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                     (coe v0)))
               (coe v3))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_updAt_600 (coe v2)
            (coe
               du_onBody_620
               (coe
                  du_redir_518
                  (coe
                     MAlonzo.Code.Data.List.Base.du_length_268
                     (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
            (coe
               du_updAt_600 (coe v1)
               (coe du_onBody_620 (coe du_unfree_560 (coe v3)))
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                        (coe v0)))
                  (coe v5) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                  (coe
                     addInt (coe (1 :: Integer))
                     (coe
                        MAlonzo.Code.Data.List.Base.du_length_268
                        (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                           (coe v0)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        addInt (coe (2 :: Integer))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                           (coe v0)))
                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42
                        (coe
                           addInt (coe (3 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                              (coe v0)))
                        (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3546))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144
                        (coe
                           addInt (coe (3 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                              (coe v0)))
                        (coe
                           addInt (coe (2 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              addInt (coe (2 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                                 (coe v0)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                        (coe
                           addInt (coe (1 :: Integer))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_length_268
                              (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0))))
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              addInt (coe (3 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                                 (coe v0)))
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           addInt (coe (4 :: Integer))
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                              (coe v0)))
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_124
                           (coe
                              addInt (coe (1 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                                 (coe v0)))
                           (coe
                              addInt (coe (4 :: Integer))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_maxF_1878
                                 (coe v0)))
                           (coe v4))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v5)
                           (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0))
-- Once.LinCore.VCode.Compile.ChainFree.entryOK
d_entryOK_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Integer -> Integer -> Maybe T_Br_418 -> Bool
d_entryOK_658 ~v0 v1 v2 v3 v4 = du_entryOK_658 v1 v2 v3 v4
du_entryOK_658 ::
  Integer -> Integer -> Integer -> Maybe T_Br_418 -> Bool
du_entryOK_658 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
           -> case coe v5 of
                C_br_420 v6 v7 v8 v9 v10
                  -> case coe v8 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe eqInt (coe v6) (coe v0))
                              (coe
                                 MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                 (coe eqInt (coe v7) (coe v1)) (coe eqInt (coe v9) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.hdr
d_hdr_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_hdr_682 ~v0 v1 v2 v3 v4 v5 ~v6 v7 v8
  = du_hdr_682 v1 v2 v3 v4 v5 v7 v8
du_hdr_682 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_hdr_682 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v8 v9 v10 v11 v12
           -> case coe v10 of
                []
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v8) (coe v3))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe eqInt (coe v9) (coe v5))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                (coe eqInt (coe v11) (coe v0))
                                (coe
                                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                   (coe
                                      du_entryOK_658 (coe v3) (coe v5) (coe v0)
                                      (coe
                                         du_brtOf_422
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190
                                            (coe v2))))
                                   (coe
                                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                      (coe
                                         eqInt
                                         (coe
                                            du_refsTo_498 (coe v1)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190
                                               (coe v2))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192
                                               (coe v2)))
                                         (coe (1 :: Integer)))
                                      (coe
                                         eqInt
                                         (coe
                                            du_refsTo_498 (coe v0)
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190
                                               (coe v2))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192
                                               (coe v2)))
                                         (coe (2 :: Integer))))))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             du_rewrite'8242'_626 (coe v2) (coe v0) (coe v1) (coe v3) (coe v4)
                             (coe v5)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v7
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.ChainFree.hdrX
d_hdrX_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_hdrX_722 ~v0 v1 v2 v3 v4 v5 ~v6 v7
  = du_hdrX_722 v1 v2 v3 v4 v5 v7
du_hdrX_722 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_hdrX_722 v0 v1 v2 v3 v4 v5
  = let v6 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v5 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v7 v8 v9 v10 v11
           -> coe
                du_hdr_682 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v8)
                (coe v5)
         _ -> coe v6)
-- Once.LinCore.VCode.Compile.ChainFree.argOK
d_argOK_760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> Maybe Integer -> Bool
d_argOK_760 ~v0 v1 v2 = du_argOK_760 v1 v2
du_argOK_760 :: Integer -> Maybe Integer -> Bool
du_argOK_760 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe eqInt (coe v2) (coe v0)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.back
d_back_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_back_768 ~v0 v1 v2 v3 v4 v5 v6 v7 v8
  = du_back_768 v1 v2 v3 v4 v5 v6 v7 v8
du_back_768 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_back_768 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                du_argOK_760 (coe v4)
                (coe
                   du_argAt_444
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v8))
                   (coe v6) (coe v2)))
             (coe
                du_hdrX_722 (coe v0) (coe v5) (coe v1) (coe v2) (coe v3)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand3
d_cand3_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_cand3_800 ~v0 v1 v2 v3 v4 v5 v6 = du_cand3_800 v1 v2 v3 v4 v5 v6
du_cand3_800 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  Integer ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_cand3_800 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    du_back_768 (coe v1) (coe v0) (coe v2) (coe v3) (coe v4) (coe v7)
                    (coe v8)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_blockAt_566
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0))
                       (coe v7))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand2
d_cand2_826 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_cand2_826 ~v0 v1 v2 v3 v4 v5 v6 = du_cand2_826 v1 v2 v3 v4 v5 v6
du_cand2_826 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Integer ->
  Integer ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_cand2_826 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_cand3_800 (coe v0) (coe v1) (coe v3) (coe v4) (coe v6)
             (coe du_jmpOf_396 (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.cand1
d_cand1_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_cand1_850 ~v0 v1 v2 v3 v4 = du_cand1_850 v1 v2 v3 v4
du_cand1_850 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_cand1_850 v0 v1 v2 v3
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
                              (coe du_badK_300 (coe v2))
                              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              (coe
                                 du_cand2_826 (coe v0) (coe v1) (coe v2) (coe v7) (coe v8)
                                 (coe du_loadOf_354 (coe v7) (coe v2)))
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.ChainFree.orM
d_orM_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
d_orM_872 ~v0 ~v1 v2 v3 = du_orM_872 v2 v3
du_orM_872 :: Maybe AgdaAny -> Maybe AgdaAny -> Maybe AgdaAny
du_orM_872 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v0
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.firstC
d_firstC_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_firstC_880 ~v0 v1 v2 v3 = du_firstC_880 v1 v2 v3
du_firstC_880 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_firstC_880 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             du_orM_872
             (coe
                du_cand1_850 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3))
                (coe
                   du_freesK_272
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3))))
             (coe
                du_firstC_880 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.pickF
d_pickF_894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_pickF_894 ~v0 v1 v2 = du_pickF_894 v1 v2
du_pickF_894 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_pickF_894 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v2
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.ChainFree.chainF
d_chainF_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_chainF_902 ~v0 v1 = du_chainF_902 v1
du_chainF_902 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_chainF_902 v0
  = coe
      du_pickF_894 (coe v0)
      (coe
         du_firstC_880 (coe v0) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
