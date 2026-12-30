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
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.WordSig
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
d_body_256 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_256 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VBlock.params
d_params_258 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_258 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.arms
d_arms_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.blocks
d_blocks_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.entry
d_entry_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.frame
d_frame_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.name
d_name_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.params
d_params_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify._.VFun.retw
d_retw_286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_286 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Compile.Simplify.usesK
d_usesK_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_usesK_366 ~v0 v1 = du_usesK_366 v1
du_usesK_366 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_usesK_366 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366 (coe v1))
             (coe du_usesK_366 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.countN
d_countN_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Integer
d_countN_388 ~v0 v1 v2 = du_countN_388 v1 v2
du_countN_388 :: Integer -> [Integer] -> Integer
du_countN_388 v0 v1
  = case coe v1 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_countN_388 (coe v0) (coe v3))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v2)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renI
d_renI_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_renI_398 ~v0 v1 v2 = du_renI_398 v1 v2
du_renI_398 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_renI_398 v0 v1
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
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v0 v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 (coe v0 v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtake_150 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vgive_156 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbump_162 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vbumpt_168 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfits_170 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vroom_174 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vkeep_178 (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.renK
d_renK_562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_renK_562 ~v0 v1 v2 = du_renK_562 v1 v2
du_renK_562 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_renK_562 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe du_renI_398 (coe v0) (coe v2))
             (coe du_renK_562 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0 v2)
             (coe v3)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v4))
             (coe v5)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v6))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zipσ
d_zipσ_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer -> Integer
d_zipσ_594 ~v0 v1 v2 v3 = du_zipσ_594 v1 v2 v3
du_zipσ_594 :: [Integer] -> [Integer] -> Integer -> Integer
du_zipσ_594 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v3) (coe v2)) (coe v5)
                    (coe du_zipσ_594 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.pickL
d_pickL_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> Integer -> AgdaAny -> AgdaAny -> AgdaAny
d_pickL_618 ~v0 ~v1 v2 v3 v4 = du_pickL_618 v2 v3 v4
du_pickL_618 :: Integer -> AgdaAny -> AgdaAny -> AgdaAny
du_pickL_618 v0 v1 v2
  = case coe v0 of
      0 -> coe v1
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.litK
d_litK_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litK_628 ~v0 v1 v2 = du_litK_628 v1 v2
du_litK_628 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litK_628 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             du_litI_630 (coe v0) (coe v2) (coe du_litK_628 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.litI
d_litI_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litI_630 ~v0 v1 v2 v3 = du_litI_630 v1 v2 v3
du_litI_630 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litI_630 v0 v1 v2
  = let v3
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
              (coe v2) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v4 v5
           -> case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                  -> coe
                       du_litIf_632
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe eqInt (coe v4) (coe v6))
                          (coe
                             eqInt (coe du_countN_388 (coe v4) (coe v0)) (coe (1 :: Integer))))
                       (coe v1) (coe v2)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196
                          (coe du_pickL_618 (coe v5) (coe v7) (coe v9))
                          (coe du_pickL_618 (coe v5) (coe v8) (coe v10)))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.litIf
d_litIf_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_litIf_632 ~v0 v1 v2 v3 v4 = du_litIf_632 v1 v2 v3 v4
du_litIf_632 ::
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_litIf_632 v0 v1 v2 v3
  = if coe v0
      then coe v3
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
             (coe v2)
-- Once.LinCore.VCode.Compile.Simplify.refsK
d_refsK_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_refsK_698 ~v0 v1 = du_refsK_698 v1
du_refsK_698 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_refsK_698 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe du_refsK_698 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.bodyAt
d_bodyAt_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_bodyAt_720 ~v0 v1 v2 = du_bodyAt_720 v1 v2
du_bodyAt_720 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_bodyAt_720 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_bodyAt_720 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.refsAt
d_refsAt_734 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
d_refsAt_734 ~v0 v1 v2 = du_refsAt_734 v1 v2
du_refsAt_734 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> [Integer]
du_refsAt_734 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         coe
           du_refsK_698
           (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_bodyAt_720 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.addNew
d_addNew_742 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_addNew_742 ~v0 v1 v2 = du_addNew_742 v1 v2
du_addNew_742 :: [Integer] -> [Integer] -> [Integer]
du_addNew_742 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v1)
             (coe du_addNew_742 (coe v3) (coe v1))
             (coe
                du_addNew_742 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reachN
d_reachN_752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_reachN_752 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_more_768 (coe v0) (coe v4) (coe v2) (coe v3)
                (coe
                   du_addNew_742
                   (coe
                      MAlonzo.Code.Data.List.Base.du_concatMap_246
                      (coe du_refsAt_734 (coe v2)) (coe v3))
                   (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify._.more
d_more_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> [Integer]
d_more_768 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v3))
      (coe v3) (coe d_reachN_752 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.reach
d_reach_772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] -> [Integer]
d_reach_772 v0 v1 v2
  = coe
      d_reachN_752 (coe v0)
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
      (coe v2)
      (coe
         du_addNew_742 (coe du_refsK_698 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.refsAll
d_refsAll_778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
d_refsAll_778 ~v0 v1 v2 v3 = du_refsAll_778 v1 v2 v3
du_refsAll_778 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer]
du_refsAll_778 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe du_refsK_698 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe du_refsAt_734 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.pureT
d_pureT_786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pureT_786 ~v0 v1 = du_pureT_786 v1
du_pureT_786 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pureT_786 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
           -> coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.WordSig.du_pureB_28
                (coe
                   MAlonzo.Code.Once.SigOp.Info.du_effect_216
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v2)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.testK
d_testK_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK_812 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_testK'8242'_814 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.testK′
d_testK'8242'_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_testK'8242'_814 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pureT_786 (coe v2))
                (coe d_testK_812 (coe v0) (coe v4) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.defsK
d_defsK_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
d_defsK_856 ~v0 v1 = du_defsK_856 v1
du_defsK_856 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> [Integer]
du_defsK_856 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368 (coe v1))
             (coe du_defsK_856 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.freshσ
d_freshσ_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
d_freshσ_878 ~v0 v1 v2 v3 v4 v5 = du_freshσ_878 v1 v2 v3 v4 v5
du_freshσ_878 ::
  [Integer] ->
  Integer -> [Integer] -> [Integer] -> Integer -> Integer
du_freshσ_878 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v4 v0)
      (coe addInt (coe v1) (coe v4))
      (coe du_zipσ_594 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.ownK
d_ownK_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_ownK_890 ~v0 v1 v2 = du_ownK_890 v1 v2
du_ownK_890 ::
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_ownK_890 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            eqInt
              (coe du_countN_388 (coe v2) (coe v0))
              (coe du_countN_388 (coe v2) (coe du_usesK_366 (coe v1)))))
      (coe du_defsK_856 (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.movesP
d_movesP_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_movesP_898 ~v0 v1 v2 v3 = du_movesP_898 v1 v2 v3
du_movesP_898 ::
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_movesP_898 v0 v1 v2
  = case coe v0 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v1 of
             [] -> coe v2
             (:) v5 v6
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v3) (coe v5))
                    (coe du_movesP_898 (coe v4) (coe v6) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.disjN
d_disjN_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_disjN_920 ~v0 v1 v2 = du_disjN_920 v1 v2
du_disjN_920 :: [Integer] -> [Integer] -> Bool
du_disjN_920 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_all_18
      (coe
         (\ v2 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v0)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.inlJ
d_inlJ_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlJ_928 v0 v1 v2 ~v3 v4 v5 v6 v7 v8
  = du_inlJ_928 v0 v1 v2 v4 v5 v6 v7 v8
du_inlJ_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [Integer] ->
  Integer ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_inlJ_928 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   du_disjN_920
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      d_testK_812 (coe v0) (coe (4 :: Integer))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                   (coe
                      du_ownK_890 (coe v2)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))))
             (coe
                du_movesP_898
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                (coe v6)
                (coe
                   du_renK_562
                   (coe
                      du_freshσ_878
                      (coe
                         du_defsK_856
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                      (coe mulInt (coe v1) (coe addInt (coe (2 :: Integer)) (coe v4)))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8))))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du_disjN_920
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                      (coe v6))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt (coe du_countN_388 (coe v5) (coe v3)) (coe (1 :: Integer)))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe eqInt (coe v5) (coe v4)))))
                (coe
                   du_movesP_898
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe v6)
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5)
                   (coe v6)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v5) (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlK
d_inlK_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_inlK_960 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v7 v8
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v7)
             (coe
                d_inlK_960 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v7 v8
        -> coe
             du_inlJ_928 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5) (coe v7)
             (coe v8) (coe du_bodyAt_720 (coe v3) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v7 v8 v9 v10 v11
        -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v7 -> coe v6
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.inlBs
d_inlBs_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_inlBs_1032 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v6 v5)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))
                   (coe
                      d_inlK_960 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v8))))
                (coe v8))
             (coe
                d_inlBs_1032 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe addInt (coe (1 :: Integer)) (coe v6)) (coe v9))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.roundU
d_roundU_1062 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundU_1062 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         d_inlK_960 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v3) (coe v2))
      (coe
         d_inlBs_1032 (coe v0) (coe v1) (coe v6) (coe v3) (coe v5) (coe v4)
         (coe (0 :: Integer)) (coe v3))
-- Once.LinCore.VCode.Compile.Simplify.roundRs
d_roundRs_1076 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundRs_1076 v0 v1 v2 v3 v4 v5
  = coe
      d_roundU_1062 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe du_usesK_366 (coe v2))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v6 ->
                  coe
                    du_usesK_366
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6))))
            (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.roundR
d_roundR_1090 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_roundR_1090 v0 v1 v2 v3 v4
  = coe
      d_roundRs_1076 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe du_refsAll_778 (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.Facts
d_Facts_1100 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Facts_1100 = erased
-- Once.LinCore.VCode.Compile.Simplify.lookF
d_lookF_1102 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
d_lookF_1102 ~v0 v1 v2 = du_lookF_1102 v1 v2
du_lookF_1102 ::
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Maybe Bool
du_lookF_1102 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_lookF_1102 (coe v0) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killF
d_killF_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killF_1114 ~v0 v1 v2 = du_killF_1114 v1 v2
du_killF_1114 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killF_1114 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v0) (coe v4)) (coe du_killF_1114 (coe v0) (coe v3))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                       (coe du_killF_1114 (coe v0) (coe v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.killsF
d_killsF_1126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_killsF_1126 ~v0 v1 v2 = du_killsF_1126 v1 v2
du_killsF_1126 ::
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_killsF_1126 v0 v1
  = case coe v0 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             du_killsF_1126 (coe v3) (coe du_killF_1114 (coe v2) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.setF
d_setF_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_setF_1136 ~v0 v1 v2 v3 = du_setF_1136 v1 v2 v3
du_setF_1136 ::
  Integer ->
  Maybe Bool ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_setF_1136 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v3))
             (coe du_killF_1114 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_killF_1114 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.stepF
d_stepF_1148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_stepF_1148 ~v0 v1 v2 = du_stepF_1148 v1 v2
du_stepF_1148 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_stepF_1148 v0 v1
  = let v2
          = coe
              du_killsF_1126
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368 (coe v0))
              (coe v1) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v3 v4
           -> coe
                du_setF_1136 (coe v3) (coe du_lookF_1102 (coe v4) (coe v1))
                (coe v1)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v3 v4
           -> coe
                du_setF_1136 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe eqInt (coe v4) (coe (0 :: Integer))))
                (coe v1)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.bindF
d_bindF_1166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindF_1166 ~v0 v1 v2 v3 v4 = du_bindF_1166 v1 v2 v3 v4
du_bindF_1166 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindF_1166 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe v3
      (:) v4 v5
        -> case coe v1 of
             [] -> coe v3
             (:) v6 v7
               -> coe
                    du_bindF_1166 (coe v5) (coe v7) (coe v2)
                    (coe
                       du_setF_1136 (coe v4) (coe du_lookF_1102 (coe v6) (coe v2))
                       (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.bindAll
d_bindAll_1194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_bindAll_1194 ~v0 v1 v2 v3 = du_bindAll_1194 v1 v2 v3
du_bindAll_1194 ::
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_bindAll_1194 v0 v1 v2
  = coe
      du_bindF_1166 (coe v0) (coe v1) (coe v2)
      (coe du_killsF_1126 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.edgeF
d_edgeF_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_edgeF_1202 ~v0 v1 v2 v3 v4 = du_edgeF_1202 v1 v2 v3 v4
du_edgeF_1202 ::
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_edgeF_1202 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             du_edgeF_1202 (coe v0) (coe v1) (coe v5)
             (coe du_stepF_1148 (coe v4) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v4))
             (coe du_bindAll_1194 (coe v1) (coe v5) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe eqInt (coe v0) (coe v5))
             (coe
                du_bindAll_1194 (coe v1) (coe v6)
                (coe
                   du_setF_1136 (coe v4)
                   (coe
                      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                   (coe v3)))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v0) (coe v7))
                (coe
                   du_bindAll_1194 (coe v1) (coe v8)
                   (coe
                      du_setF_1136 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                      (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.predIx
d_predIx_1254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe Integer
d_predIx_1254 ~v0 v1 v2 v3 = du_predIx_1254 v1 v2 v3
du_predIx_1254 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Maybe Integer
du_predIx_1254 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v0
                (coe
                   du_refsK_698
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1))
             (coe
                du_predIx_1254 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.factsIn
d_factsIn_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsIn_1268 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> let v6 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   eqInt (coe du_countN_388 (coe v5) (coe v4)) (coe (1 :: Integer)))
                (coe
                   d_factsAt_1270 (coe v0) (coe v6) (coe v2) (coe v3) (coe v4)
                   (coe v5)
                   (coe
                      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                      (\ v7 ->
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe du_bodyAt_720 (coe v3) (coe v5))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Simplify.factsAt
d_factsAt_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsAt_1270 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v5
         (coe du_refsK_698 (coe v2)))
      (coe
         du_edgeF_1202 (coe v5) (coe v6) (coe v2)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         d_factsPre_1272 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6)
         (coe du_predIx_1254 (coe v5) (coe (0 :: Integer)) (coe v3)))
-- Once.LinCore.VCode.Compile.Simplify.factsPre
d_factsPre_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_factsPre_1272 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  du_edgeF_1202 (coe v5) (coe v6)
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v9))
                  (coe
                     d_factsIn_1268 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                     (coe v8)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe du_bodyAt_720 (coe v3) (coe v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrK
d_thrK_1332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_thrK_1332 ~v0 v1 v2 = du_thrK_1332 v1 v2
du_thrK_1332 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_thrK_1332 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_thrK_1332 (coe du_stepF_1148 (coe v2) (coe v0)) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             du_thrB_1334 (coe du_lookF_1102 (coe v2) (coe v0)) (coe v2)
             (coe v3) (coe v4) (coe v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrB
d_thrB_1334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_thrB_1334 ~v0 v1 v2 v3 v4 v5 v6 = du_thrB_1334 v1 v2 v3 v4 v5 v6
du_thrB_1334 ::
  Maybe Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_thrB_1334 v0 v1 v2 v3 v4 v5
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> if coe v6
             then coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2) (coe v3)
             else coe
                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v4) (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v1) (coe v2)
             (coe v3) (coe v4) (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrBs
d_thrBs_1396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_thrBs_1396 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      [] -> coe v6
      (:) v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v5 v4)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v7))
                   (coe
                      du_thrK_1332
                      (coe
                         d_factsIn_1268 (coe v0) (coe (4 :: Integer)) (coe v1) (coe v2)
                         (coe v3) (coe v5))
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v7))))
                (coe v7))
             (coe
                d_thrBs_1396 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v8))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.thrR
d_thrR_1422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrR_1422 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_thrK_1332 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe v1))
      (coe
         d_thrBs_1396 (coe v0) (coe v1) (coe v2)
         (coe du_refsAll_778 (coe v1) (coe v2) (coe v3)) (coe v3)
         (coe (0 :: Integer)) (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.thrEB
d_thrEB_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_thrEB_1430 v0 v1
  = coe
      d_thrR_1422 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe
         d_reach_772 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.targets
d_targets_1434 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [[Integer]]
d_targets_1434 ~v0 v1 = du_targets_1434 v1
du_targets_1434 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [[Integer]]
du_targets_1434 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe du_refsK_698 (coe v1))
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v3 ->
                      coe
                        du_refsK_698
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3))))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.rounds
d_rounds_1442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rounds_1442 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_next_1458 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   d_thrEB_1430 (coe v0)
                   (coe
                      d_roundR_1090 (coe v0) (coe v1)
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))
                      (coe
                         d_reach_772 (coe v0)
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v3))))))
-- Once.LinCore.VCode.Compile.Simplify._.next
d_next_1458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_next_1458 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_eqL_768
         (coe du_targets_1434 (coe v3)) (coe du_targets_1434 (coe v4)))
      (coe v4) (coe d_rounds_1442 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Simplify.specT
d_specT_1462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_specT_1462 ~v0 v1 = du_specT_1462 v1
du_specT_1462 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_specT_1462 v0
  = let v1 = coe du_pureT_786 (coe v0) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.specOK
d_specOK_1476 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_specOK_1476 ~v0 v1 v2 = du_specOK_1476 v1 v2
du_specOK_1476 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_specOK_1476 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> case coe v0 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> let v5 = subInt (coe v0) (coe (1 :: Integer)) in
                     coe
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_specT_1462 (coe v3))
                          (coe du_specOK_1476 (coe v5) (coe v4)))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.resolveT
d_resolveT_1504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveT_1504 ~v0 v1 v2 v3 v4 v5
  = du_resolveT_1504 v1 v2 v3 v4 v5
du_resolveT_1504 ::
  Maybe Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveT_1504 v0 v1 v2 v3 v4
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> if coe v5
             then coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v1) (coe v2))
             else coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3) (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveB
d_resolveB_1530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveB_1530 ~v0 v1 v2 = du_resolveB_1530 v1 v2
du_resolveB_1530 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveB_1530 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.resolveK
d_resolveK_1538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_resolveK_1538 ~v0 v1 v2 = du_resolveK_1538 v1 v2
du_resolveK_1538 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_resolveK_1538 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> coe
                du_resolveB_1530 (coe v3)
                (coe
                   du_resolveK_1538 (coe du_stepF_1148 (coe v3) (coe v0)) (coe v4))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
           -> coe
                du_resolveT_1504 (coe du_lookF_1102 (coe v3) (coe v0)) (coe v4)
                (coe v5) (coe v6) (coe v7)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.specIf
d_specIf_1562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_specIf_1562 ~v0 v1 v2 v3 = du_specIf_1562 v1 v2 v3
du_specIf_1562 ::
  Bool ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_specIf_1562 v0 v1 v2
  = if coe v0
      then case coe v2 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v1)
                       (coe v3))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Compile.Simplify.specBlk
d_specBlk_1574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_specBlk_1574 ~v0 v1 v2 v3 = du_specBlk_1574 v1 v2 v3
du_specBlk_1574 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_specBlk_1574 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             du_specIf_1562
             (coe
                du_specOK_1476 (coe (6 :: Integer))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
             (coe
                du_resolveK_1538
                (coe
                   du_bindAll_1194
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                   (coe v1) (coe v0))
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.SpecS
d_SpecS_1586 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_SpecS_1586 = erased
-- Once.LinCore.VCode.Compile.Simplify.specE
d_specE_1588 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specE_1588 ~v0 v1 v2 v3 = du_specE_1588 v1 v2 v3
du_specE_1588 ::
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specE_1588 v0 v1 v2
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
d_specI_1602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specI_1602 ~v0 v1 v2 = du_specI_1602 v1 v2
du_specI_1602 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specI_1602 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specK
d_specK_1610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specK_1610 ~v0 v1 v2 v3 v4 = du_specK_1610 v1 v2 v3 v4
du_specK_1610 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specK_1610 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
        -> coe
             du_specI_1602 (coe v4)
             (coe
                du_specK_1610 (coe v0) (coe du_stepF_1148 (coe v4) (coe v1))
                (coe v5) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5
        -> coe
             du_specJ_1616
             (coe
                du_specE_1588
                (coe
                   du_specBlk_1574 (coe v1) (coe v5)
                   (coe du_bodyAt_720 (coe v0) (coe v4)))
                (coe v4) (coe v3))
             (coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
        -> coe
             du_specBr_1612 (coe v0) (coe v4)
             (coe
                du_specE_1588
                (coe
                   du_specBlk_1574
                   (coe
                      du_setF_1136 (coe v4)
                      (coe
                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                      (coe v1))
                   (coe v6) (coe du_bodyAt_720 (coe v0) (coe v5)))
                (coe v5) (coe v3))
             (coe v6)
             (coe
                du_setF_1136 (coe v4)
                (coe
                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                (coe v1))
             (coe v7) (coe v8)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr
d_specBr_1612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr_1612 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_specBr_1612 v1 v2 v3 v4 v5 v6 v7
du_specBr_1612 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr_1612 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
        -> coe
             du_specBr2_1614 (coe v1) (coe v7) (coe v3)
             (coe
                du_specE_1588
                (coe
                   du_specBlk_1574 (coe v4) (coe v6)
                   (coe du_bodyAt_720 (coe v0) (coe v5)))
                (coe v5) (coe v8))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBr2
d_specBr2_1614 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBr2_1614 ~v0 v1 v2 v3 v4 v5 = du_specBr2_1614 v1 v2 v3 v4 v5
du_specBr2_1614 ::
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specBr2_1614 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v0) (coe v1)
                (coe v2) (coe v5) (coe v4))
             (coe v6)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specJ
d_specJ_1616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specJ_1616 ~v0 v1 v2 = du_specJ_1616 v1 v2
du_specJ_1616 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specJ_1616 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v2) (coe v1))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.consB
d_consB_1702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_consB_1702 ~v0 v1 v2 = du_consB_1702 v1 v2
du_consB_1702 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_consB_1702 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v2))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specBs
d_specBs_1710 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specBs_1710 v0 v1 v2 v3
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> coe
             d_specB1_1712 (coe v0) (coe v1) (coe v5)
             (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
             (coe
                du_specK_1610 (coe v1)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specB1
d_specB1_1712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specB1_1712 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> coe
             du_consB_1702
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224 (coe v3)
                (coe v5))
             (coe d_specBs_1710 (coe v0) (coe v1) (coe v2) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB2
d_specEB2_1736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB2_1736 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             du_specEB3_1738 (coe v3)
             (coe d_specBs_1710 (coe v0) (coe v2) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.specEB3
d_specEB3_1738 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB3_1738 ~v0 v1 v2 = du_specEB3_1738 v1 v2
du_specEB3_1738 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_specEB3_1738 v0 v1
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
d_specEB_1754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_specEB_1754 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             d_specEB2_1736 (coe v0)
             (coe
                du_specK_1610 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v2)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.mentionsI
d_mentionsI_1760 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_mentionsI_1760 ~v0 v1 v2 = du_mentionsI_1760 v1 v2
du_mentionsI_1760 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_mentionsI_1760 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
            (coe v1)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v0
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
            (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.firstMv
d_firstMv_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_firstMv_1766 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
           -> coe d_firstMvI_1768 (coe v0) (coe v1) (coe v4) (coe v5)
         _ -> coe v3)
-- Once.LinCore.VCode.Compile.Simplify.firstMvI
d_firstMvI_1768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_firstMvI_1768 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v1
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                    (coe v2)))
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
              (coe d_firstMv_1766 (coe v0) (coe v1) (coe v3)) in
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
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v1
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                         (coe v2)))
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                   (coe d_firstMv_1766 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanTo
d_cleanTo_1794 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_cleanTo_1794 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v5 v6
           -> coe d_cleanToI_1796 (coe v0) (coe v1) (coe v2) (coe v5) (coe v6)
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.cleanToI
d_cleanToI_1796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_cleanToI_1796 v0 v1 v2 v3 v4
  = let v5
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Data.Bool.Base.d_not_22
                 (coe du_mentionsI_1760 (coe v1) (coe v3)))
              (coe d_cleanTo_1794 (coe v0) (coe v1) (coe v2) (coe v4)) in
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
                      (coe du_mentionsI_1760 (coe v1) (coe v3)))
                   (coe d_cleanTo_1794 (coe v0) (coe v1) (coe v2) (coe v4)))
         _ -> coe v5)
-- Once.LinCore.VCode.Compile.Simplify.rmMv
d_rmMv_1830 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_rmMv_1830 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe d_rmMvI_1832 (coe v0) (coe v1) (coe v3) (coe v4)
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.rmMvI
d_rmMvI_1832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_rmMvI_1832 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
              (coe d_rmMv_1830 (coe v0) (coe v1) (coe v3)) in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v6) (coe v1)) (coe v3)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                   (coe d_rmMv_1830 (coe v0) (coe v1) (coe v3)))
         _ -> coe v4)
-- Once.LinCore.VCode.Compile.Simplify.moveOf
d_moveOf_1858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
d_moveOf_1858 ~v0 v1 v2 = du_moveOf_1858 v1 v2
du_moveOf_1858 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Maybe Integer
du_moveOf_1858 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
           -> let v5 = coe du_moveOf_1858 (coe v0) (coe v4) in
              coe
                (case coe v3 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v6 v7
                     -> coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                          (coe eqInt (coe v7) (coe v0))
                          (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v6))
                          (coe du_moveOf_1858 (coe v0) (coe v4))
                   _ -> coe v5)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Simplify.afterMv
d_afterMv_1860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_afterMv_1860 ~v0 v1 v2 = du_afterMv_1860 v1 v2
du_afterMv_1860 ::
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_afterMv_1860 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> let v4 = coe du_afterMv_1860 (coe v0) (coe v3) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v6) (coe v0)) (coe v3)
                       (coe du_afterMv_1860 (coe v0) (coe v3))
                _ -> coe v4)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.Simplify.oneDef
d_oneDef_1898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
d_oneDef_1898 ~v0 v1 = du_oneDef_1898 v1
du_oneDef_1898 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Maybe Integer
du_oneDef_1898 v0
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
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.coalK
d_coalK_1922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalK_1922 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             d_coalI_1924 (coe v0) (coe v1) (coe v3)
             (coe d_coalK_1922 (coe v0) (coe v1) (coe v4))
      _ -> coe v2
-- Once.LinCore.VCode.Compile.Simplify.coalI
d_coalI_1924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalI_1924 v0 v1 v2 v3
  = coe
      d_coalD_1926 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe du_oneDef_1898 (coe v2))
-- Once.LinCore.VCode.Compile.Simplify.coalD
d_coalD_1926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalD_1926 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe du_countN_388 (coe v5) (coe v1)) (coe (1 :: Integer)))
             (coe
                d_coalX_1928 (coe v0) (coe v5) (coe v2) (coe v3)
                (coe d_firstMv_1766 (coe v0) (coe v5) (coe v3)))
             (coe
                d_coalW_1930 (coe v0) (coe v1) (coe v5) (coe v2) (coe v3)
                (coe du_moveOf_1858 (coe v5) (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalX
d_coalX_1928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalX_1928 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_cleanTo_1794 (coe v0) (coe v5) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_renI_398
                   (coe
                      (\ v6 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v6) (coe v1)) (coe v5) (coe v6)))
                   (coe v2))
                (coe d_rmMv_1830 (coe v0) (coe v1) (coe v3)))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalW
d_coalW_1930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_coalW_1930 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe d_cleanTo_1794 (coe v0) (coe v6) (coe v2) (coe v4))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      eqInt
                      (coe
                         du_countN_388 (coe v2)
                         (coe du_usesK_366 (coe du_afterMv_1860 (coe v2) (coe v4))))
                      (coe (0 :: Integer)))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                      (coe
                         eqInt (coe du_countN_388 (coe v2) (coe v1))
                         (coe du_countN_388 (coe v2) (coe du_usesK_366 (coe v4))))
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2
                            (coe du_defsK_856 (coe v4)))))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_renI_398
                   (coe
                      (\ v7 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v7) (coe v2)) (coe v6) (coe v7)))
                   (coe v3))
                (coe
                   du_renK_562
                   (coe
                      (\ v7 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v7) (coe v2)) (coe v6) (coe v7)))
                   (coe d_rmMv_1830 (coe v0) (coe v2) (coe v4))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v3)
             (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.coalU
d_coalU_2000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_coalU_2000 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v1))
      (coe
         d_coalK_1922 (coe v0) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3))
                 (coe
                    d_coalK_1922 (coe v0) (coe v2)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Simplify.coalF
d_coalF_2008 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_coalF_2008 v0 v1
  = coe
      d_coalU_2000 (coe v0) (coe v1)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_366
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v2 ->
                  coe
                    du_usesK_366
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
-- Once.LinCore.VCode.Compile.Simplify.below
d_below_2014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer
d_below_2014 ~v0 v1 v2 = du_below_2014 v1 v2
du_below_2014 :: [Integer] -> Integer -> Integer
du_below_2014 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> coe
             addInt (coe du_below_2014 (coe v3) (coe v1))
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe ltInt (coe v2) (coe v1)) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.relK
d_relK_2024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_relK_2024 ~v0 v1 v2 = du_relK_2024 v1 v2
du_relK_2024 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_relK_2024 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
             (coe du_relK_2024 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v0 v2)
             (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v2)
             (coe v0 v3) (coe v4) (coe v0 v5) (coe v6)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.keepBs
d_keepBs_2056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_keepBs_2056 ~v0 v1 v2 v3 v4 = du_keepBs_2056 v1 v2 v3 v4
du_keepBs_2056 ::
  (Integer -> Integer) ->
  [Integer] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
du_keepBs_2056 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v2 v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v4))
                   (coe
                      du_relK_2024 (coe v0)
                      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4))))
                (coe
                   du_keepBs_2056 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5)))
             (coe
                du_keepBs_2056 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.dropR
d_dropR_2074 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dropR_2074 ~v0 v1 v2 v3 = du_dropR_2074 v1 v2 v3
du_dropR_2074 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dropR_2074 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_relK_2024 (coe du_below_2014 (coe v2)) (coe v0))
      (coe
         du_keepBs_2056 (coe du_below_2014 (coe v2)) (coe v2)
         (coe (0 :: Integer)) (coe v1))
-- Once.LinCore.VCode.Compile.Simplify.simpEB
d_simpEB_2082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_simpEB_2082 v0 v1
  = coe
      du_dropR_2074
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe
         d_reach_772 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
-- Once.LinCore.VCode.Compile.Simplify.litFs
d_litFs_2086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_litFs_2086 ~v0 v1 v2 = du_litFs_2086 v1 v2
du_litFs_2086 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_litFs_2086 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0))
      (coe
         du_litK_628 (coe v1)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    du_litK_628 (coe v1)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Simplify.litF
d_litF_2094 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_litF_2094 ~v0 v1 = du_litF_2094 v1
du_litF_2094 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_litF_2094 v0
  = coe
      du_litFs_2086 (coe v0)
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_usesK_366
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246
            (coe
               (\ v1 ->
                  coe
                    du_usesK_366
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))))
-- Once.LinCore.VCode.Compile.Simplify.simpH
d_simpH_2100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpH_2100 ~v0 v1 v2 = du_simpH_2100 v1 v2
du_simpH_2100 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_simpH_2100 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Simplify.maxL
d_maxL_2106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_maxL_2106 ~v0 = du_maxL_2106
du_maxL_2106 :: [Integer] -> Integer
du_maxL_2106
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.Simplify.maxK
d_maxK_2108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_maxK_2108 ~v0 v1 = du_maxK_2108 v1
du_maxK_2108 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_maxK_2108 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe du_maxL_2106 (coe du_usesK_366 (coe v0)))
      (coe du_maxL_2106 (coe du_defsK_856 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.maxF
d_maxF_2112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_maxF_2112 ~v0 v1 = du_maxF_2112 v1
du_maxF_2112 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_maxF_2112 v0
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
         (coe
            du_maxL_2106
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
         (coe
            du_maxK_2108
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe
                       du_maxL_2106
                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1)))
                    (coe
                       du_maxK_2108
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
-- Once.LinCore.VCode.Compile.Simplify.simpG
d_simpG_2120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpG_2120 v0 v1
  = coe
      du_simpH_2100 (coe v1)
      (coe
         d_simpEB_2082 (coe v0)
         (coe
            d_rounds_1442 (coe v0)
            (coe addInt (coe (1 :: Integer)) (coe du_maxF_2112 (coe v1)))
            (coe
               addInt (coe (1 :: Integer))
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
            (coe
               d_specEB_1754 (coe v0)
               (coe
                  d_simpEB_2082 (coe v0)
                  (coe
                     d_rounds_1442 (coe v0)
                     (coe addInt (coe (1 :: Integer)) (coe du_maxF_2112 (coe v1)))
                     (coe
                        addInt (coe (1 :: Integer))
                        (coe
                           MAlonzo.Code.Data.List.Base.du_length_268
                           (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                        (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1))
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1))))))))
-- Once.LinCore.VCode.Compile.Simplify.plainR
d_plainR_2124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_plainR_2124 ~v0 v1 = du_plainR_2124 v1
du_plainR_2124 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_plainR_2124 v0
  = let v1 = coe du_pureT_786 (coe v0) in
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
d_skipR_2144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_skipR_2144 ~v0 v1 v2 = du_skipR_2144 v1 v2
du_skipR_2144 ::
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_skipR_2144 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_plainR_2124 (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_366
                  (coe v1))))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v0
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                  (coe v1)))))
-- Once.LinCore.VCode.Compile.Simplify.consR
d_consR_2150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_consR_2150 ~v0 v1 v2 = du_consR_2150 v1 v2
du_consR_2150 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_consR_2150 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v0)
                (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.readsI
d_readsI_2158 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_readsI_2158 ~v0 v1 v2 = du_readsI_2158 v1 v2
du_readsI_2158 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_readsI_2158 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 (coe v2)
             (coe v0 v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 (coe v0 v2)
             (coe v3) (coe v0 v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 (coe v2)
             (coe MAlonzo.Code.Data.List.Base.du_map_22 (coe v0) (coe v3))
             (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 (coe v2)
             (coe v0 v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 (coe v2)
             (coe v0 v3)
      _ -> coe v1
-- Once.LinCore.VCode.Compile.Simplify.readAs
d_readAs_2206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_readAs_2206 ~v0 v1 v2 v3 = du_readAs_2206 v1 v2 v3
du_readAs_2206 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_readAs_2206 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v0
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                      (coe v3)))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_342 v1
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                      (coe v3))))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_readsI_2158
                   (coe
                      (\ v5 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                   (coe v3))
                (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                (coe
                   du_readsI_2158
                   (coe
                      (\ v5 ->
                         coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                   (coe v3))
                (coe du_readAs_2206 (coe v0) (coe v1) (coe v4)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 (coe v3)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v5 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v5) (coe v0)) (coe v1) (coe v5)))
                (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v3))
             (coe v4)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v8) (coe v0)) (coe v1) (coe v8)))
                (coe v5))
             (coe v6)
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v8 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v8) (coe v0)) (coe v1) (coe v8)))
                (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206
             (coe
                MAlonzo.Code.Data.List.Base.du_map_22
                (coe
                   (\ v4 ->
                      coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe eqInt (coe v4) (coe v0)) (coe v1) (coe v4)))
                (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.allocR
d_allocR_2260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_allocR_2260 ~v0 v1 v2 v3 = du_allocR_2260 v1 v2 v3
du_allocR_2260 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_allocR_2260 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v3 v4
        -> let v5
                 = coe
                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                     (coe du_skipR_2144 (coe v0) (coe v3))
                     (coe
                        du_consR_2150 (coe v3)
                        (coe du_allocR_2260 (coe v0) (coe v1) (coe v4)))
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
                             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 (coe v6) (coe v0))
                             (coe du_readAs_2206 (coe v6) (coe v0) (coe v4))))
                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                _ -> coe v5)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v3 v4 v5 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.lenK
d_lenK_2312 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_lenK_2312 ~v0 v1 = du_lenK_2312 v1
du_lenK_2312 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_lenK_2312 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> coe addInt (coe (1 :: Integer)) (coe du_lenK_2312 (coe v3))
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseN
d_reuseN_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseN_2320 v0 v1 v2
  = case coe v1 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (case coe v2 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v4 v5
                  -> let v6
                           = coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v4)
                               (coe d_reuseN_2320 (coe v0) (coe v3) (coe v5)) in
                     coe
                       (case coe v4 of
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v7 v8
                            -> coe
                                 d_reuseF1_2322 (coe v0) (coe v3) (coe v7) (coe v8) (coe v5)
                                 (coe du_allocR_2260 (coe v7) (coe v8) (coe v5))
                          _ -> coe v6)
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v4 v5 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v4 v5 v6 v7 v8
                  -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v4 -> coe v2
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.Simplify.reuseF1
d_reuseF1_2322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseF1_2322 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe d_reuseN_2320 (coe v0) (coe v1) (coe v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 (coe v2)
                (coe v3))
             (coe d_reuseN_2320 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.reuseK
d_reuseK_2382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_reuseK_2382 v0 v1
  = coe
      d_reuseN_2320 (coe v0)
      (coe addInt (coe (1 :: Integer)) (coe du_lenK_2312 (coe v1)))
      (coe v1)
-- Once.LinCore.VCode.Compile.Simplify.reuseF
d_reuseF_2386 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_reuseF_2386 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v1))
      (coe
         d_reuseK_2382 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2))
                 (coe
                    d_reuseK_2382 (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v1)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v1))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Simplify.zfuseK
d_zfuseK_2392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_zfuseK_2392 ~v0 v1 = du_zfuseK_2392 v1
du_zfuseK_2392 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
du_zfuseK_2392 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> let v3
                 = coe
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                     (coe du_zfuseK_2392 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v4 v5
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v6 v7
                         -> case coe v6 of
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v8 v9
                                -> coe
                                     MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                     (coe eqInt (coe v4) (coe v9))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v1)
                                        (coe
                                           MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                           (coe
                                              MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106
                                              (coe v8) (coe v5))
                                           (coe du_zfuseK_2392 (coe v7))))
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192
                                        (coe v1) (coe du_zfuseK_2392 (coe v2)))
                              _ -> coe v3
                       _ -> coe v3
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v4 v5
                  -> case coe v2 of
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v6 v7 v8 v9 v10
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                              (coe eqInt (coe v4) (coe v6))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 (coe v5)
                                    (coe v9) (coe v10) (coe v7) (coe v8)))
                              (coe v0)
                       _ -> coe v3
                _ -> coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1 -> coe v0
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Simplify.zfuseF
d_zfuseF_2438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_zfuseF_2438 ~v0 v1 = du_zfuseF_2438 v1
du_zfuseF_2438 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_zfuseF_2438 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun'8242'_260
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0))
      (coe
         du_zfuseK_2392
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_224
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v1))
                 (coe
                    du_zfuseK_2392
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Simplify.simpF
d_simpF_2444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_simpF_2444 v0 v1
  = coe d_simpG_2120 (coe v0) (coe du_litF_2094 (coe v1))
