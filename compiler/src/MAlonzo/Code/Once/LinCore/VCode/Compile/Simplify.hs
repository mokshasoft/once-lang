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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify where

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
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Sink
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Simplify._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.body
d_body_208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_body_208 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.params
d_params_210 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 -> [AgdaAny]
d_params_210 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.blocks
d_blocks_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_blocks_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.entry
d_entry_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_entry_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.frame
d_frame_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_frame_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.name
d_name_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.retw
d_retw_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_retw_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify.usesK
d_usesK_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
d_usesK_290 ~v0 v1 = du_usesK_290 v1
du_usesK_290 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
du_usesK_290 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292 (coe v1))
             (coe du_usesK_290 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.countN
d_countN_312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countN_312 ~v0 v1 v2 = du_countN_312 v1 v2
du_countN_312 :: Integer -> [Integer] -> Integer
du_countN_312 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_countN_312 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v2)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renI
d_renI_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_renI_322 ~v0 v1 v2 = du_renI_322 v1 v2
du_renI_322 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_renI_322 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0 v2)
             (coe v3) (coe v0 v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 (coe v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_106 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_106 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_116 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_116 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_124 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_124 (coe v0 v2)
             (coe v0 v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renK
d_renK_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_renK_424 ~v0 v1 v2 = du_renK_424 v1 v2
du_renK_424 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_renK_424 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
             (coe du_renI_322 (coe v0) (coe v2))
             (coe du_renK_424 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe v5)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zipσ
d_zipσ_456 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer
d_zipσ_456 ~v0 v1 v2 v3 = du_zipσ_456 v1 v2 v3
du_zipσ_456 :: [Integer] -> [Integer] -> Integer -> Integer
du_zipσ_456 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v2)) (coe v5)
                    (coe du_zipσ_456 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.pickL
d_pickL_480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_480 ~v0 ~v1 v2 v3 v4 = du_pickL_480 v2 v3 v4
du_pickL_480 :: Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_480 v0 v1 v2
  = case coe v0 of
      0 -> coe v1
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.litK
d_litK_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_litK_490 ~v0 v1 v2 = du_litK_490 v1 v2
du_litK_490 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_litK_490 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> coe
             du_litI_492 (coe v0) (coe v2) (coe du_litK_490 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.litI
d_litI_492 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_litI_492 ~v0 v1 v2 v3 = du_litI_492 v1 v2 v3
du_litI_492 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_litI_492 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v1)
              (coe v2) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v4 v5
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v6 v7 v8 v9 v10
                  -> coe
                       du_litIf_494
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v4) (coe v6))
                          (coe
                             eqInt (coe du_countN_312 (coe v4) (coe v0)) (coe (1 :: Integer))))
                       (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136
                          (coe du_pickL_480 (coe v5) (coe v7) (coe v9))
                          (coe du_pickL_480 (coe v5) (coe v8) (coe v10)))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.litIf
d_litIf_494 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_litIf_494 ~v0 v1 v2 v3 v4 = du_litIf_494 v1 v2 v3 v4
du_litIf_494 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_litIf_494 v0 v1 v2 v3
  = if coe v0
      then coe v3
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v1)
             (coe v2)
-- Once.LinCore.VCode.Compile.Simplify.refsK
d_refsK_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
d_refsK_560 ~v0 v1 = du_refsK_560 v1
du_refsK_560 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
du_refsK_560 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe du_refsK_560 (coe v2)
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
-- Once.LinCore.VCode.Compile.Simplify.bodyAt
d_bodyAt_582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
d_bodyAt_582 ~v0 v1 v2 = du_bodyAt_582 v1 v2
du_bodyAt_582 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
du_bodyAt_582 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_bodyAt_582 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.refsAt
d_refsAt_596 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [Integer]
d_refsAt_596 ~v0 v1 v2 = du_refsAt_596 v1 v2
du_refsAt_596 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [Integer]
du_refsAt_596 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_refsK_560
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_bodyAt_582 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.addNew
d_addNew_604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_addNew_604 ~v0 v1 v2 = du_addNew_604 v1 v2
du_addNew_604 :: [Integer] -> [Integer] -> [Integer]
du_addNew_604 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v2 v1)
             (coe du_addNew_604 (coe v3) (coe v1))
             (coe
                du_addNew_604 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reachN
d_reachN_614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> [Integer]
d_reachN_614 ~v0 v1 v2 v3 = du_reachN_614 v1 v2 v3
du_reachN_614 ::
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> [Integer]
du_reachN_614 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (coe
                du_reachN_614 (coe v3) (coe v1)
                (coe
                   du_addNew_604
                   (coe
                      MAlonzo.Code.Data.List.Base.du_concatMap_246
                      (coe du_refsAt_596 (coe v1)) (coe v2))
                   (coe v2)))
-- Once.LinCore.VCode.Compile.Simplify.reach
d_reach_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> [Integer]
d_reach_626 ~v0 v1 v2 = du_reach_626 v1 v2
du_reach_626 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] -> [Integer]
du_reach_626 v0 v1
  = coe
      du_reachN_614
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))
      (coe v1)
      (coe
         du_addNew_604 (coe du_refsK_560 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.refsAll
d_refsAll_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> [Integer]
d_refsAll_632 ~v0 v1 v2 v3 = du_refsAll_632 v1 v2 v3
du_refsAll_632 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> [Integer]
du_refsAll_632 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_refsK_560 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe du_refsAt_596 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.pureT
d_pureT_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureT_640 ~v0 v1 = du_pureT_640 v1
du_pureT_640 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureT_640 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Sink.du_pureE_292
                (coe
                   MAlonzo.Code.Once.SigOp.Info.du_effect_216
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.testK
d_testK_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_testK_662 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe d_testK'8242'_664 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.testK′
d_testK'8242'_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_testK'8242'_664 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureT_640 (coe v2))
                (coe d_testK_662 (coe v0) (coe v4) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.defsK
d_defsK_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
d_defsK_706 ~v0 v1 = du_defsK_706 v1
du_defsK_706 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
du_defsK_706 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294 (coe v1))
             (coe du_defsK_706 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.freshσ
d_freshσ_728 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_freshσ_728 ~v0 v1 v2 v3 v4 v5 = du_freshσ_728 v1 v2 v3 v4 v5
du_freshσ_728 ::
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
du_freshσ_728 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v4 v0)
      (coe addInt (coe v1) (coe v4))
      (coe du_zipσ_456 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.ownK
d_ownK_740 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_ownK_740 ~v0 v1 v2 = du_ownK_740 v1 v2
du_ownK_740 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
du_ownK_740 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            eqInt
              (coe du_countN_312 (coe v2) (coe v0))
              (coe du_countN_312 (coe v2) (coe du_usesK_290 (coe v1)))))
      (coe du_defsK_706 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.movesP
d_movesP_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_movesP_748 ~v0 v1 v2 v3 = du_movesP_748 v1 v2 v3
du_movesP_748 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_movesP_748 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3) (coe v5))
                    (coe du_movesP_748 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.disjN
d_disjN_770 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_disjN_770 ~v0 v1 v2 = du_disjN_770 v1 v2
du_disjN_770 :: [Integer] -> [Integer] -> Bool
du_disjN_770 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v2 v0)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.inlJ
d_inlJ_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_inlJ_778 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_inlJ_778 v0 v1 v2 v4 v5 v6 v7 v8
du_inlJ_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_inlJ_778 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_disjN_770
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v8))
                   (coe v6))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      d_testK_662 (coe v0) (coe (4 :: Integer))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8)))
                   (coe
                      du_ownK_740 (coe v2)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8)))))
             (coe
                du_movesP_748
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v8))
                (coe v6)
                (coe
                   du_renK_424
                   (coe
                      du_freshσ_728
                      (coe
                         du_defsK_706
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8)))
                      (coe mulInt (coe v1) (coe addInt (coe (2 :: Integer)) (coe v4)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8))))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_disjN_770
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v8))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt (coe du_countN_312 (coe v5) (coe v3)) (coe (1 :: Integer)))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe eqInt (coe v5) (coe v4)))))
                (coe
                   du_movesP_748
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v8))
                   (coe v6)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v5)
                   (coe v6)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlK
d_inlK_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_inlK_810 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v7 v8
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v7)
             (coe
                d_inlK_810 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v7 v8
        -> coe
             du_inlJ_778 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v7)
             (coe v8) (coe du_bodyAt_582 (coe v3) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v7 v8 v9 v10 v11
        -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v7 -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlBs
d_inlBs_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_inlBs_882 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v6 v5)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v8))
                   (coe
                      d_inlK_810 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v8))))
                (coe v8))
             (coe
                d_inlBs_882 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.roundU
d_roundU_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundU_912 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         d_inlK_810 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v3) (coe v2))
      (coe
         d_inlBs_882 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5) (coe v4)
         (coe (0 :: Integer)) (coe v3))
-- Once.LinCore.VCode.Compile.Simplify.roundRs
d_roundRs_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundRs_926 v0 v1 v2 v3 v4 v5
  = coe
      d_roundU_912 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_usesK_290 (coe v2))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v6 ->
                  coe
                    du_usesK_290
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v6))))
            (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.roundR
d_roundR_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundR_940 v0 v1 v2 v3 v4
  = coe
      d_roundRs_926 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_refsAll_632 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.Facts
d_Facts_950 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Facts_950 = erased
-- Once.LinCore.VCode.Compile.Simplify.lookF
d_lookF_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
d_lookF_952 ~v0 v1 v2 = du_lookF_952 v1 v2
du_lookF_952 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
du_lookF_952 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_lookF_952 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killF
d_killF_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killF_964 ~v0 v1 v2 = du_killF_964 v1 v2
du_killF_964 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killF_964 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4)) (coe du_killF_964 (coe v0) (coe v3))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                       (coe du_killF_964 (coe v0) (coe v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killsF
d_killsF_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killsF_976 ~v0 v1 v2 = du_killsF_976 v1 v2
du_killsF_976 ::
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killsF_976 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe du_killsF_976 (coe v3) (coe du_killF_964 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.setF
d_setF_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_setF_986 ~v0 v1 v2 v3 = du_setF_986 v1 v2 v3
du_setF_986 ::
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_setF_986 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v3))
             (coe du_killF_964 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_killF_964 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.stepF
d_stepF_998 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_stepF_998 ~v0 v1 v2 = du_stepF_998 v1 v2
du_stepF_998 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_stepF_998 v0 v1
  = let v2
          = coe
              du_killsF_976
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294 (coe v0))
              (coe v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v3 v4
           -> coe
                du_setF_986 (coe v3) (coe du_lookF_952 (coe v4) (coe v1)) (coe v1)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v3 v4
           -> coe
                du_setF_986 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe eqInt (coe v4) (coe (0 :: Integer))))
                (coe v1)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.bindF
d_bindF_1016 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindF_1016 ~v0 v1 v2 v3 v4 = du_bindF_1016 v1 v2 v3 v4
du_bindF_1016 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindF_1016 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v1 of
             [] -> coe v3
             (:) v6 v7
               -> coe
                    du_bindF_1016 (coe v5) (coe v7) (coe v2)
                    (coe
                       du_setF_986 (coe v4) (coe du_lookF_952 (coe v6) (coe v2)) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.bindAll
d_bindAll_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindAll_1044 ~v0 v1 v2 v3 = du_bindAll_1044 v1 v2 v3
du_bindAll_1044 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindAll_1044 v0 v1 v2
  = coe
      du_bindF_1016 (coe v0) (coe v1) (coe v2)
      (coe du_killsF_976 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.edgeF
d_edgeF_1052 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_edgeF_1052 ~v0 v1 v2 v3 v4 = du_edgeF_1052 v1 v2 v3 v4
du_edgeF_1052 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_edgeF_1052 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v4 v5
        -> coe
             du_edgeF_1052 (coe v0) (coe v1) (coe v5)
             (coe du_stepF_998 (coe v4) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v4))
             (coe du_bindAll_1044 (coe v1) (coe v5) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v5))
             (coe
                du_bindAll_1044 (coe v1) (coe v6)
                (coe
                   du_setF_986 (coe v4)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                   (coe v3)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v7))
                (coe
                   du_bindAll_1044 (coe v1) (coe v8)
                   (coe
                      du_setF_986 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                      (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v4
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.predIx
d_predIx_1104 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Maybe Integer
d_predIx_1104 ~v0 v1 v2 v3 = du_predIx_1104 v1 v2 v3
du_predIx_1104 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Maybe Integer
du_predIx_1104 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v0
                (coe
                   du_refsK_560
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             (coe
                du_predIx_1104 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.factsIn
d_factsIn_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsIn_1118 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v6 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   eqInt (coe du_countN_312 (coe v5) (coe v4)) (coe (1 :: Integer)))
                (coe
                   d_factsAt_1120 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                      (\ v7 ->
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v7))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe du_bodyAt_582 (coe v3) (coe v5))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.factsAt
d_factsAt_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsAt_1120 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v5
         (coe du_refsK_560 (coe v2)))
      (coe
         du_edgeF_1052 (coe v5) (coe v6) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         d_factsPre_1122 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6)
         (coe du_predIx_1104 (coe v5) (coe (0 :: Integer)) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.factsPre
d_factsPre_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsPre_1122 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  du_edgeF_1052 (coe v5) (coe v6)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v9))
                  (coe
                     d_factsIn_1118 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe du_bodyAt_582 (coe v3) (coe v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrK
d_thrK_1182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_thrK_1182 ~v0 v1 v2 = du_thrK_1182 v1 v2
du_thrK_1182 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_thrK_1182 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
             (coe du_thrK_1182 (coe du_stepF_998 (coe v2) (coe v0)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe
             du_thrB_1184 (coe du_lookF_952 (coe v2) (coe v0)) (coe v2) (coe v3)
             (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrB
d_thrB_1184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_thrB_1184 ~v0 v1 v2 v3 v4 v5 v6 = du_thrB_1184 v1 v2 v3 v4 v5 v6
du_thrB_1184 ::
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_thrB_1184 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> if coe v6
             then coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v2) (coe v3)
             else coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v4) (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 (coe v1) (coe v2)
             (coe v3) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrBs
d_thrBs_1246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_thrBs_1246 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v5 v4)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v7))
                   (coe
                      du_thrK_1182
                      (coe
                         d_factsIn_1118 (coe v0) (coe (4 :: Integer)) (coe v1) (coe v2)
                         (coe v3) (coe v5))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v7))))
                (coe v7))
             (coe
                d_thrBs_1246 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrR
d_thrR_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrR_1272 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_thrK_1182 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe v1))
      (coe
         d_thrBs_1246 (coe v0) (coe v1) (coe v2)
         (coe du_refsAll_632 (coe v1) (coe v2) (coe v3)) (coe v3)
         (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.thrEB
d_thrEB_1280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrEB_1280 v0 v1
  = coe
      d_thrR_1272 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe
         du_reach_626
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.rounds
d_rounds_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rounds_1284 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_rounds_1284 (coe v0) (coe v1) (coe v4)
                (coe
                   d_thrEB_1280 (coe v0)
                   (coe
                      d_roundR_940 (coe v0) (coe v1)
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
                      (coe
                         du_reach_626
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))
-- Once.LinCore.VCode.Compile.Simplify.specT
d_specT_1296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_specT_1296 ~v0 v1 = du_specT_1296 v1
du_specT_1296 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_specT_1296 v0
  = let v1 = coe du_pureT_640 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.specOK
d_specOK_1310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_specOK_1310 ~v0 v1 v2 = du_specOK_1310 v1 v2
du_specOK_1310 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
du_specOK_1310 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
           -> case coe v0 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
                     coe
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_specT_1296 (coe v3))
                          (coe du_specOK_1310 (coe v5) (coe v4)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.resolveT
d_resolveT_1338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_resolveT_1338 ~v0 v1 v2 v3 v4 v5
  = du_resolveT_1338 v1 v2 v3 v4 v5
du_resolveT_1338 ::
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_resolveT_1338 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> if coe v5
             then coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v1) (coe v2))
             else coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v3) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveB
d_resolveB_1364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_resolveB_1364 ~v0 v1 v2 = du_resolveB_1364 v1 v2
du_resolveB_1364 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_resolveB_1364 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveK
d_resolveK_1372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_resolveK_1372 ~v0 v1 v2 = du_resolveK_1372 v1 v2
du_resolveK_1372 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_resolveK_1372 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
           -> coe
                du_resolveB_1364 (coe v3)
                (coe
                   du_resolveK_1372 (coe du_stepF_998 (coe v3) (coe v0)) (coe v4))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
           -> coe
                du_resolveT_1338 (coe du_lookF_952 (coe v3) (coe v0)) (coe v4)
                (coe v5) (coe v6) (coe v7)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.specIf
d_specIf_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
d_specIf_1396 ~v0 v1 v2 v3 = du_specIf_1396 v1 v2 v3
du_specIf_1396 ::
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
du_specIf_1396 v0 v1 v2
  = if coe v0
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164 (coe v1)
                       (coe v3))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.Simplify.specBlk
d_specBlk_1408 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
d_specBlk_1408 ~v0 v1 v2 v3 = du_specBlk_1408 v1 v2 v3
du_specBlk_1408 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
du_specBlk_1408 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             du_specIf_1396
             (coe
                du_specOK_1310 (coe (6 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v3))
             (coe
                du_resolveK_1372
                (coe
                   du_bindAll_1044
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v3))
                   (coe v1) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.SpecS
d_SpecS_1420 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_SpecS_1420 = erased
-- Once.LinCore.VCode.Compile.Simplify.specE
d_specE_1422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specE_1422 ~v0 v1 v2 v3 = du_specE_1422 v1 v2 v3
du_specE_1422 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specE_1422 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                       (coe addInt (coe (1 :: Integer)) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specI
d_specI_1436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specI_1436 ~v0 v1 v2 = du_specI_1436 v1 v2
du_specI_1436 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specI_1436 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specK
d_specK_1444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specK_1444 ~v0 v1 v2 v3 v4 = du_specK_1444 v1 v2 v3 v4
du_specK_1444 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specK_1444 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v4 v5
        -> coe
             du_specI_1436 (coe v4)
             (coe
                du_specK_1444 (coe v0) (coe du_stepF_998 (coe v4) (coe v1))
                (coe v5) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v4 v5
        -> coe
             du_specJ_1450
             (coe
                du_specE_1422
                (coe
                   du_specBlk_1408 (coe v1) (coe v5)
                   (coe du_bodyAt_582 (coe v0) (coe v4)))
                (coe v4) (coe v3))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v4 v5 v6 v7 v8
        -> coe
             du_specBr_1446 (coe v0) (coe v4)
             (coe
                du_specE_1422
                (coe
                   du_specBlk_1408
                   (coe
                      du_setF_986 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                      (coe v1))
                   (coe v6) (coe du_bodyAt_582 (coe v0) (coe v5)))
                (coe v5) (coe v3))
             (coe v6)
             (coe
                du_setF_986 (coe v4)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                (coe v1))
             (coe v7) (coe v8)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr
d_specBr_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr_1446 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_specBr_1446 v1 v2 v3 v4 v5 v6 v7
du_specBr_1446 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr_1446 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_specBr2_1448 (coe v1) (coe v7) (coe v3)
             (coe
                du_specE_1422
                (coe
                   du_specBlk_1408 (coe v4) (coe v6)
                   (coe du_bodyAt_582 (coe v0) (coe v5)))
                (coe v5) (coe v8))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr2
d_specBr2_1448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr2_1448 ~v0 v1 v2 v3 v4 v5 = du_specBr2_1448 v1 v2 v3 v4 v5
du_specBr2_1448 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr2_1448 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 (coe v0) (coe v1)
                (coe v2) (coe v5) (coe v4))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specJ
d_specJ_1450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specJ_1450 ~v0 v1 v2 = du_specJ_1450 v1 v2
du_specJ_1450 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specJ_1450 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v2) (coe v1))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.consB
d_consB_1536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_1536 ~v0 v1 v2 = du_consB_1536 v1 v2
du_consB_1536 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_1536 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBs
d_specBs_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBs_1544 v0 v1 v2 v3
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> coe
             d_specB1_1546 (coe v0) (coe v1) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v4))
             (coe
                du_specK_1444 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specB1
d_specB1_1546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specB1_1546 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_1536
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164 (coe v3)
                (coe v5))
             (coe d_specBs_1544 (coe v0) (coe v1) (coe v2) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB2
d_specEB2_1570 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB2_1570 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             du_specEB3_1572 (coe v3)
             (coe d_specBs_1544 (coe v0) (coe v2) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB3
d_specEB3_1572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB3_1572 ~v0 v1 v2 = du_specEB3_1572 v1 v2
du_specEB3_1572 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specEB3_1572 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB
d_specEB_1588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB_1588 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             d_specEB2_1570 (coe v0)
             (coe
                du_specK_1444 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.mentionsI
d_mentionsI_1594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_mentionsI_1594 ~v0 v1 v2 = du_mentionsI_1594 v1 v2
du_mentionsI_1594 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_mentionsI_1594 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294
            (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.firstMv
d_firstMv_1600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Maybe Integer
d_firstMv_1600 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v4 v5
           -> coe d_firstMvI_1602 (coe v0) (coe v1) (coe v4) (coe v5)
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.firstMvI
d_firstMvI_1602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Maybe Integer
d_firstMvI_1602 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v1
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292
                    (coe v2)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              (coe d_firstMv_1600 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v1
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292
                         (coe v2)))
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                   (coe d_firstMv_1600 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanTo
d_cleanTo_1628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_cleanTo_1628 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v5 v6
           -> coe d_cleanToI_1630 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanToI
d_cleanToI_1630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Bool
d_cleanToI_1630 v0 v1 v2 v3 v4
  = let v5
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Data.Bool.Base.d_not_22
                 (coe du_mentionsI_1594 (coe v1) (coe v3)))
              (coe d_cleanTo_1628 (coe v0) (coe v1) (coe v2) (coe v4)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v7) (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe du_mentionsI_1594 (coe v1) (coe v3)))
                   (coe d_cleanTo_1628 (coe v0) (coe v1) (coe v2) (coe v4)))
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Simplify.rmMv
d_rmMv_1664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_rmMv_1664 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe d_rmMvI_1666 (coe v0) (coe v1) (coe v3) (coe v4)
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.rmMvI
d_rmMvI_1666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_rmMvI_1666 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
              (coe d_rmMv_1664 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1)) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
                   (coe d_rmMv_1664 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.oneDef
d_oneDef_1692 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
d_oneDef_1692 ~v0 v1 = du_oneDef_1692 v1
du_oneDef_1692 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
du_oneDef_1692 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> case coe v4 of
                (:) v5 v6
                  -> case coe v6 of
                       [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v1
                _ -> coe v1
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.coalK
d_coalK_1712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_coalK_1712 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe
             d_coalI_1714 (coe v0) (coe v1) (coe v3)
             (coe d_coalK_1712 (coe v0) (coe v1) (coe v4))
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.coalI
d_coalI_1714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_coalI_1714 v0 v1 v2 v3
  = coe
      d_coalD_1716 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_oneDef_1692 (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.coalD
d_coalD_1716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_coalD_1716 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_countN_312 (coe v5) (coe v1)) (coe (1 :: Integer)))
             (coe
                d_coalX_1718 (coe v0) (coe v5) (coe v2) (coe v3)
                (coe d_firstMv_1600 (coe v0) (coe v5) (coe v3)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalX
d_coalX_1718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_coalX_1718 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_cleanTo_1628 (coe v0) (coe v5) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
                (coe
                   du_renI_322
                   (coe
                      (\ v6 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v6) (coe v1)) (coe v5) (coe v6)))
                   (coe v2))
                (coe d_rmMv_1664 (coe v0) (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalU
d_coalU_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_coalU_1766 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_196
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v1))
      (coe
         d_coalK_1712 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v3))
                 (coe
                    d_coalK_1712 (coe v0) (coe v2)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.coalF
d_coalF_1774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_coalF_1774 v0 v1
  = coe
      d_coalU_1766 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_290
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_usesK_290
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))))
-- Once.LinCore.VCode.Compile.Simplify.below
d_below_1780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer
d_below_1780 ~v0 v1 v2 = du_below_1780 v1 v2
du_below_1780 :: [Integer] -> Integer -> Integer
du_below_1780 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_below_1780 (coe v3) (coe v1))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe ltInt (coe v2) (coe v1)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.relK
d_relK_1790 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_relK_1790 ~v0 v1 v2 = du_relK_1790 v1 v2
du_relK_1790 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_relK_1790 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v2)
             (coe du_relK_1790 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 (coe v2)
             (coe v0 v3) (coe v4) (coe v0 v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.keepBs
d_keepBs_1822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_keepBs_1822 ~v0 v1 v2 v3 v4 = du_keepBs_1822 v1 v2 v3 v4
du_keepBs_1822 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
du_keepBs_1822 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v2 v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v4))
                   (coe
                      du_relK_1790 (coe v0)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4))))
                (coe
                   du_keepBs_1822 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
             (coe
                du_keepBs_1822 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.dropR
d_dropR_1840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dropR_1840 ~v0 v1 v2 v3 = du_dropR_1840 v1 v2 v3
du_dropR_1840 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dropR_1840 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_relK_1790 (coe du_below_1780 (coe v2)) (coe v0))
      (coe
         du_keepBs_1822 (coe du_below_1780 (coe v2)) (coe v2)
         (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.simpEB
d_simpEB_1848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_simpEB_1848 ~v0 v1 = du_simpEB_1848 v1
du_simpEB_1848 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_simpEB_1848 v0
  = coe
      du_dropR_1840
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0))
      (coe
         du_reach_626
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.litFs
d_litFs_1852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_litFs_1852 ~v0 v1 v2 = du_litFs_1852 v1 v2
du_litFs_1852 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_litFs_1852 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_196
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
      (coe
         du_litK_490 (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v2))
                 (coe
                    du_litK_490 (coe v1)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.litF
d_litF_1860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_litF_1860 ~v0 v1 = du_litF_1860 v1
du_litF_1860 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_litF_1860 v0
  = coe
      du_litFs_1852 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_290
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v1 ->
                  coe
                    du_usesK_290
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v1))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0))))
-- Once.LinCore.VCode.Compile.Simplify.simpH
d_simpH_1866 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_simpH_1866 ~v0 v1 v2 = du_simpH_1866 v1 v2
du_simpH_1866 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_simpH_1866 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_196
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0))
-- Once.LinCore.VCode.Compile.Simplify.maxL
d_maxL_1872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxL_1872 ~v0 = du_maxL_1872
du_maxL_1872 :: [Integer] -> Integer
du_maxL_1872
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.Simplify.maxK
d_maxK_1874 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Integer
d_maxK_1874 ~v0 v1 = du_maxK_1874 v1
du_maxK_1874 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Integer
du_maxK_1874 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe du_maxL_1872 (coe du_usesK_290 (coe v0)))
      (coe du_maxL_1872 (coe du_defsK_706 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.maxF
d_maxF_1878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_maxF_1878 ~v0 v1 = du_maxF_1878 v1
du_maxF_1878 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
du_maxF_1878 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_maxL_1872
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0)))
         (coe
            du_maxK_1874
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_maxL_1872
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v1)))
                    (coe
                       du_maxK_1874
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v1))))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.simpG
d_simpG_1886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_simpG_1886 v0 v1
  = coe
      du_simpH_1866 (coe v1)
      (coe
         du_simpEB_1848
         (coe
            d_rounds_1284 (coe v0)
            (coe addInt (coe (1 :: Integer)) (coe du_maxF_1878 (coe v1)))
            (coe
               addInt (coe (1 :: Integer))
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))))
            (coe
               d_specEB_1588 (coe v0)
               (coe
                  du_simpEB_1848
                  (coe
                     d_rounds_1284 (coe v0)
                     (coe addInt (coe (1 :: Integer)) (coe du_maxF_1878 (coe v1)))
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Data.List.Base.du_length_268
                           (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v1))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))))))))
-- Once.LinCore.VCode.Compile.Simplify.plainR
d_plainR_1890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_plainR_1890 ~v0 v1 = du_plainR_1890 v1
du_plainR_1890 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_plainR_1890 v0
  = let v1 = coe du_pureT_640 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.skipR
d_skipR_1910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_skipR_1910 ~v0 v1 v2 = du_skipR_1910 v1 v2
du_skipR_1910 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_skipR_1910 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_plainR_1890 (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292
                  (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294
                  (coe v1)))))
-- Once.LinCore.VCode.Compile.Simplify.consR
d_consR_1916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_consR_1916 ~v0 v1 v2 = du_consR_1916 v1 v2
du_consR_1916 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_consR_1916 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.allocR
d_allocR_1924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_allocR_1924 ~v0 v1 v2 v3 = du_allocR_1924 v1 v2 v3
du_allocR_1924 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
du_allocR_1924 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                     (coe du_skipR_1910 (coe v0) (coe v3))
                     (coe
                        du_consR_1916 (coe v3)
                        (coe du_allocR_1924 (coe v0) (coe v1) (coe v4)))
                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) in
           coe
             (case coe v3 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v1) (coe v7))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v6) (coe v0))
                             (coe v4)))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.lenK
d_lenK_1976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Integer
d_lenK_1976 ~v0 v1 = du_lenK_1976 v1
du_lenK_1976 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> Integer
du_lenK_1976 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
           -> coe addInt (coe (1 :: Integer)) (coe du_lenK_1976 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseN
d_reuseN_1984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_reuseN_1984 v0 v1 v2
  = case coe v1 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v4 v5
                  -> let v6
                           = coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v4)
                               (coe d_reuseN_1984 (coe v0) (coe v3) (coe v5)) in
                     coe
                       (case coe v4 of
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v7 v8
                            -> coe
                                 d_reuseF1_1986 (coe v0) (coe v3) (coe v7) (coe v8) (coe v5)
                                 (coe du_allocR_1924 (coe v7) (coe v8) (coe v5))
                          _ -> coe v6)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v4 v5 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v4 v5 v6 v7 v8
                  -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v4 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148 -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Simplify.reuseF1
d_reuseF1_1986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_reuseF1_1986 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe d_reuseN_1984 (coe v0) (coe v1) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v2)
                (coe v3))
             (coe d_reuseN_1984 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reuseK
d_reuseK_2046 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_reuseK_2046 v0 v1
  = coe
      d_reuseN_1984 (coe v0)
      (coe addInt (coe (1 :: Integer)) (coe du_lenK_1976 (coe v1)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseF
d_reuseF_2050 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_reuseF_2050 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_196
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v1))
      (coe
         d_reuseK_2046 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v2))
                 (coe
                    d_reuseK_2046 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.simpF
d_simpF_2056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_simpF_2056 v0 v1
  = coe d_simpG_1886 (coe v0) (coe du_litF_1860 (coe v1))
