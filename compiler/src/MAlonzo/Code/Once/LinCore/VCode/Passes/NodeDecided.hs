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

module MAlonzo.Code.Once.LinCore.VCode.Passes.NodeDecided where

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
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Normalise
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.Machine.Literals
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeStep
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeStepPick
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Passes.NodeDecided._.LF
d_LF_11 a0 = ()
-- Once.LinCore.VCode.Passes.NodeDecided._.LTy
d_LTy_13 a0 = ()
-- Once.LinCore.VCode.Passes.NodeDecided._.ldConst
d_ldConst_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_ldConst_14 ~v0 = du_ldConst_14
du_ldConst_14 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_ldConst_14
  = coe MAlonzo.Code.Once.LinCore.Machine.Literals.du_ldConst_856
-- Once.LinCore.VCode.Passes.NodeDecided._.wordOf
d_wordOf_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_wordOf_16 ~v0 = du_wordOf_16
du_wordOf_16 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_wordOf_16
  = coe MAlonzo.Code.Once.LinCore.Machine.Literals.du_wordOf_860
-- Once.LinCore.VCode.Passes.NodeDecided._.Defs
d_Defs_24 a0 a1 = ()
-- Once.LinCore.VCode.Passes.NodeDecided._.LTm
d_LTm_28 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_28 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._.AKey
d_AKey_40 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_AKey_40 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._.univ
d_univ_44 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_univ_44 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
-- Once.LinCore.VCode.Passes.NodeDecided._.Key
d_Key_86 a0 a1 = ()
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun
d_VFun_120 a0 a1 = ()
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.arms
d_arms_126 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_126 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.blocks
d_blocks_128 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_128 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.entry
d_entry_130 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_130 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.frame
d_frame_132 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_132 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.name
d_name_134 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_134 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.params
d_params_136 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_136 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.VFun.retw
d_retw_138 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_138 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.recOn
d_recOn_144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_recOn_144 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
-- Once.LinCore.VCode.Passes.NodeDecided._.Lowering.recForm
d_recForm_460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Bool ->
  Integer ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_recForm_460 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recForm_7698
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) v1 v2 v3 v4
      v5 v6 v7 v8 v9 v10 v11 v12 v14
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv
d_RecInv_1834 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.G
d_G_1848 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_G_1848 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_G_1824
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.L
d_L_1850 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Layered_1320
d_L_1850 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_L_1826
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.c
d_c_1852 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_c_1852 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_c_1832
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.nilS
d_nilS_1854 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nilS_1854 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.nodeS
d_nodeS_1856 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nodeS_1856 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.wA
d_wA_1858 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Words_1172
d_wA_1858 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_wA_1828
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.RecInv.z
d_z_1860 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_z_1860 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.d_z_1830
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._.kidsOf
d_kidsOf_1870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  Integer -> [Integer]
d_kidsOf_1870 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
-- Once.LinCore.VCode.Passes.NodeDecided._.wsz
d_wsz_1874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_1874 ~v0 = du_wsz_1874
du_wsz_1874 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_1874 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Passes.NodeDecided.∧₂
d_'8743''8322'_1884 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_1884 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._.NCTY
d_NCTY_1898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_NCTY_1898 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
      (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
         (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
-- Once.LinCore.VCode.Passes.NodeDecided._.frD
d_frD_1900 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frD_1900 ~v0 ~v1 ~v2 = du_frD_1900
du_frD_1900 :: Integer
du_frD_1900 = coe (0 :: Integer)
-- Once.LinCore.VCode.Passes.NodeDecided._.PvD
d_PvD_1902 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_PvD_1902 ~v0 ~v1 = du_PvD_1902
du_PvD_1902 :: [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_PvD_1902 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
-- Once.LinCore.VCode.Passes.NodeDecided._.oVD
d_oVD_1904
  = error
      "MAlonzo Runtime Error: postulate evaluated: Once.LinCore.VCode.Passes.NodeDecided._.oVD"
-- Once.LinCore.VCode.Passes.NodeDecided._.lokD
d_lokD_1906 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lokD_1906 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._.keyOK
d_keyOK_1910 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_keyOK_1910 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v8 v9 v10 v14
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v15 v16 v17
                  -> case coe v15 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v18
                         -> case coe v16 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v19
                                -> let v20
                                         = MAlonzo.Code.Data.Bool.Base.d_not_22
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
                                                (coe
                                                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                   (coe v0))
                                                (coe v5)
                                                (coe
                                                   MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092
                                                   v8 v9 v10 v14)) in
                                   coe
                                     (case coe v19 of
                                        MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v21 v22
                                          -> case coe v21 of
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                 -> case coe v17 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v23
                                                        -> case coe v23 of
                                                             MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                                               -> coe
                                                                    du_byR_1932 (coe v0) (coe v1)
                                                                    (coe v2) (coe v3) (coe v4)
                                                                    (coe v8) (coe v9) (coe v10)
                                                                    (coe v22) (coe v18) (coe v14)
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
                                                                       (coe
                                                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                          (coe v0))
                                                                       (coe v5)
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092
                                                                          v8 v9 v10 v14))
                                                             _ -> coe v20
                                                      _ -> coe v20
                                               _ -> coe v20
                                        _ -> coe v20)
                              _ -> coe v7
                       _ -> coe v7
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v8 v9 v10 v15
           -> case coe v5 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v16 v17 v18
                  -> case coe v16 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v19
                         -> case coe v19 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v20 v21
                                -> case coe v20 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v22
                                       -> let v23
                                                = MAlonzo.Code.Data.Bool.Base.d_not_22
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
                                                       (coe
                                                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                          (coe v0))
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                                          (coe v16)
                                                          (coe
                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                          (coe v18))
                                                       (coe
                                                          MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                                          v8 v9 v10 v15)) in
                                          coe
                                            (case coe v22 of
                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148 v24 v25
                                                 -> case coe v24 of
                                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
                                                        -> case coe v18 of
                                                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198 v26
                                                               -> case coe v26 of
                                                                    MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50
                                                                      -> coe
                                                                           du_byR_2084 (coe v0)
                                                                           (coe v1) (coe v2)
                                                                           (coe v3) (coe v4)
                                                                           (coe v8) (coe v9)
                                                                           (coe v10) (coe v25)
                                                                           (coe v21) (coe v15)
                                                                           (coe
                                                                              MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
                                                                              (coe
                                                                                 MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                                                                 (coe v0))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                                                                 (coe v16)
                                                                                 (coe
                                                                                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                                                                 (coe v18))
                                                                              (coe
                                                                                 MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                                                                 v8 v9 v10 v15))
                                                                    _ -> coe v23
                                                             _ -> coe v23
                                                      _ -> coe v23
                                               _ -> coe v23)
                                     _ -> coe v7
                              _ -> coe v7
                       _ -> coe v7
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v7)
-- Once.LinCore.VCode.Passes.NodeDecided._._.byR
d_byR_1932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byR_1932 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ~v12
  = du_byR_1932 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
du_byR_1932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool -> Bool
du_byR_1932 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = if coe v11
      then coe
             du_byI_1940 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v9) (coe v10)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_rec'45'inv_1856
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v5) (coe v7) (coe v9)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                   (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                (coe v10))
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.LinCore.VCode.Passes.NodeDecided._._._.byI
d_byI_1940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
d_byI_1940 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 v10 ~v11 v12
  = du_byI_1940 v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v12
du_byI_1940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
du_byI_1940 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_rinv_1838 v11 v12 v13 v14 v15
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_layered_1324 v19
               -> coe
                    seq (coe v13)
                    (coe
                       du_byF_1956 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v7) (coe v8) (coe v11) (coe v9) (coe v19) (coe v14)
                       (coe v15)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recForm_7698
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                          (coe
                             MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                             (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                          (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v4)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe
                                MAlonzo.Code.Data.List.Base.d_upTo_402
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                          (coe v5) (coe v8)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v11))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                          (coe v7)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v11))
                          (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._.byF
d_byF_1956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byF_1956 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 v14 v15
           ~v16 ~v17 v18 ~v19
  = du_byF_1956 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v14 v15 v18
du_byF_1956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_byF_1956 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = case coe v14 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v15
        -> coe
             du_byP_1966 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.du_shape_4030
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                   (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                   (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v4)
                (coe v5) (coe v7)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v9))
                (coe v8)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v9))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                (coe v10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._.byP
d_byP_1966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool
d_byP_1966 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 v14 v15
           ~v16 ~v17 ~v18 ~v19 v20
  = du_byP_1966 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v14 v15 v20
du_byP_1966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool
du_byP_1966 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = case coe v14 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v15
        -> coe
             du_byK_2034 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13) (coe v15)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v9) (coe (0 :: Integer)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v15
        -> coe
             du_byK_1990 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13) (coe v15)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v9) (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.zS
d_zS_1974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zS_1974 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_zS_1974 v20
du_zS_1974 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_zS_1974 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_zS_3056
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.cS
d_cS_1976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cS_1976 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_cS_1976 v20
du_cS_1976 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_cS_1976 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_cS_3078
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tp
d_tp_1978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
d_tp_1978 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_tp_1978 v20
du_tp_1978 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
du_tp_1978 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tp_3082
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tqs
d_tqs_1980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
d_tqs_1980 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_tqs_1980 v20
du_tqs_1980 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
du_tqs_1980 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tqs_3084
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.hd
d_hd_1986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd_1986 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.byK
d_byK_1990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byK_1990 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 v14 v15
           ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22
  = du_byK_1990 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v14 v15 v20 v21
du_byK_1990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] -> Bool
du_byK_1990 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = let v16 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v15 of
         (:) v17 v18
           -> case coe v18 of
                (:) v19 v20
                  -> case coe v20 of
                       []
                         -> coe
                              du_byE_2002 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                              (coe v13) (coe v14) (coe v17) (coe v19)
                              (coe
                                 MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
                                 (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe du_tp_1978 (coe v14))
                                    (coe
                                       MAlonzo.Code.Data.List.Base.du_reverse_444
                                       (coe du_tqs_1980 (coe v14))))
                                 (coe v15))
                       _ -> coe v16
                _ -> coe v16
         _ -> coe v16)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._._.byE
d_byE_2002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
d_byE_2002 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 v14 v15
           ~v16 ~v17 ~v18 ~v19 v20 v21 v22 ~v23 v24
  = du_byE_2002
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v14 v15 v20 v21 v22 v24
du_byE_2002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
du_byE_2002 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = case coe v17 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
        -> if coe v18
             then coe
                    seq (coe v19)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeStepPick.du_pickStep_4372
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                             (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                          (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe MAlonzo.Code.Once.LinCore.Machine.Literals.du_wordOf_860)
                          (coe MAlonzo.Code.Once.LinCore.Machine.Literals.du_ldConst_856)
                          (coe (\ v20 -> 0 :: Integer))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v9)
                          (coe v11) (coe v8)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.du_foldI'45'own_1882
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                             (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v5)
                             (coe v7) (coe v8) (coe v9) (coe v6) (coe v10) (coe v11) (coe v12)
                             (coe v13))
                          (coe v18) (coe MAlonzo.Code.Once.LinCore.Lower.du_nameR_816 v4)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe v15) (coe v16)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe du_zS_1974 (coe v14))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.du_nodesOf_2926
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.C_pick_862)
                             (coe du_cS_1976 (coe v14)))
                          (coe d_oVD_1904 v0 v1 v2 v3) (coe du_cS_1976 (coe v14))))
             else coe seq (coe v19) (coe v18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.zS
d_zS_2024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zS_2024 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_zS_2024 v20
du_zS_2024 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_zS_2024 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_zS_3056
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.cS
d_cS_2026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cS_2026 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_cS_2026 v20
du_cS_2026 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_cS_2026 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_cS_3078
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tp
d_tp_2028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
d_tp_2028 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_tp_2028 v20
du_tp_2028 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
du_tp_2028 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tp_3082
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tqs
d_tqs_2030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
d_tqs_2030 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20
  = du_tqs_2030 v20
du_tqs_2030 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
du_tqs_2030 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tqs_3084
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.byK
d_byK_2034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byK_2034 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 v14 v15
           ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22
  = du_byK_2034 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v14 v15 v20 v21
du_byK_2034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] -> Bool
du_byK_2034 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = let v16 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v15 of
         (:) v17 v18
           -> case coe v18 of
                (:) v19 v20
                  -> case coe v20 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr.du_plainE_2876
                                 (coe du_zS_2024 (coe v14)))
                              (coe
                                 du_byE_2046 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v14) (coe v17) (coe v19)
                                 (coe
                                    MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
                                    (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe du_tp_2028 (coe v14))
                                       (coe
                                          MAlonzo.Code.Data.List.Base.du_reverse_444
                                          (coe du_tqs_2030 (coe v14))))
                                    (coe v15)))
                       _ -> coe v16
                _ -> coe v16
         _ -> coe v16)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._._.byE
d_byE_2046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
d_byE_2046 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 v14 v15
           ~v16 ~v17 ~v18 ~v19 v20 v21 v22 ~v23 v24
  = du_byE_2046
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v14 v15 v20 v21 v22 v24
du_byE_2046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
du_byE_2046 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = case coe v17 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
        -> if coe v18
             then coe
                    seq (coe v19)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeStep.du_facts'63'_4050
                       (coe
                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                       (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                       (coe
                          MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                          (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                       (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v9)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.du_foldI'45'own_1882
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v5)
                          (coe v7) (coe v8) (coe v9) (coe v6) (coe v10) (coe v11) (coe v12)
                          (coe v13))
                       (coe v18) (coe MAlonzo.Code.Once.LinCore.Lower.du_nameR_816 v4)
                       (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                       (coe v15) (coe v16)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe du_zS_2024 (coe v14))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe du_cS_2026 (coe v14))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             else coe seq (coe v19) (coe v18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._.byR
d_byR_2084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byR_2084 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 ~v10 v11 v12 ~v13
  = du_byR_2084 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12
du_byR_2084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool -> Bool
du_byR_2084 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = if coe v11
      then coe
             du_byI_2092 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v9) (coe v10)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.du_rec'45'inv_1856
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v5) (coe v7)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))))
                   (coe v9))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v8)))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                   (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                (coe v10))
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.LinCore.VCode.Passes.NodeDecided._._._.byI
d_byI_2092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
d_byI_2092 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 v9 ~v10 v11 ~v12 v13
  = du_byI_2092 v0 v1 v2 v3 v4 v5 v6 v7 v9 v11 v13
du_byI_2092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_RecInv_1794 ->
  Bool
du_byI_2092 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = case coe v10 of
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_rinv_1838 v11 v12 v13 v14 v15
        -> case coe v12 of
             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.C_layered_1324 v19
               -> coe
                    seq (coe v13)
                    (coe
                       du_byF_2108 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                       (coe v6) (coe v7) (coe v8) (coe v11) (coe v9) (coe v19) (coe v14)
                       (coe v15)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recForm_7698
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                          (coe
                             MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                             (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                          (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v4)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                             (coe
                                MAlonzo.Code.Data.List.Base.d_upTo_402
                                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
                          (coe v5)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v11))
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                      (coe v11))))
                             (coe v8))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                                (coe
                                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140)
                                   (coe v11)))
                             (coe
                                MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                          (coe v7)
                          (coe
                             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v11))
                          (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._.byF
d_byF_2108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byF_2108 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 v13 ~v14 v15
           v16 ~v17 ~v18 v19 ~v20
  = du_byF_2108 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v13 v15 v16 v19
du_byF_2108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  Maybe [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_byF_2108 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = case coe v14 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v15
        -> coe
             du_byP_2118 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.du_shapeG_3236
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                (coe
                   MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                   (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                   (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                   (coe
                      MAlonzo.Code.Data.List.Base.d_upTo_402
                      (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))))
                (coe v4) (coe v5) (coe v7)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v9))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v9))
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
                         (coe
                            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v9))))
                   (coe v8))
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.du_shapeF_758
                      (coe
                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
                         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140) (coe v9)))
                   (coe
                      MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                      (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)))
                (coe v10))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._.byP
d_byP_2118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool
d_byP_2118 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 v13 ~v14 v15
           v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_byP_2118 v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v13 v15 v16 v21
du_byP_2118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool
du_byP_2118 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = case coe v14 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v15
        -> coe
             du_byK_2186 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13) (coe v15)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v9) (coe (0 :: Integer)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v15
        -> coe
             du_byK_2142 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
             (coe v13) (coe v15)
             (coe
                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Tree.d_kidsOf_882
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                (coe v9) (coe (0 :: Integer)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.zS
d_zS_2126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zS_2126 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_zS_2126 v21
du_zS_2126 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_zS_2126 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_zS_3056
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.cS
d_cS_2128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cS_2128 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_cS_2128 v21
du_cS_2128 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_cS_2128 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_cS_3078
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tp
d_tp_2130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
d_tp_2130 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_tp_2130 v21
du_tp_2130 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
du_tp_2130 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tp_3082
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tqs
d_tqs_2132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
d_tqs_2132 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_tqs_2132 v21
du_tqs_2132 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
du_tqs_2132 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tqs_3084
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.hd
d_hd_2138 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd_2138 = erased
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.byK
d_byK_2142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byK_2142 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 v13 ~v14 v15
           v16 ~v17 ~v18 ~v19 ~v20 v21 v22 ~v23
  = du_byK_2142
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v13 v15 v16 v21 v22
du_byK_2142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] -> Bool
du_byK_2142 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = let v16 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v15 of
         (:) v17 v18
           -> case coe v18 of
                (:) v19 v20
                  -> case coe v20 of
                       []
                         -> coe
                              du_byE_2154 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                              (coe v13) (coe v14) (coe v17) (coe v19)
                              (coe
                                 MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
                                 (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe du_tp_2130 (coe v14))
                                    (coe
                                       MAlonzo.Code.Data.List.Base.du_reverse_444
                                       (coe du_tqs_2132 (coe v14))))
                                 (coe v15))
                       _ -> coe v16
                _ -> coe v16
         _ -> coe v16)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._._.byE
d_byE_2154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
d_byE_2154 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 v13 ~v14 v15
           v16 ~v17 ~v18 ~v19 ~v20 v21 v22 v23 ~v24 v25
  = du_byE_2154
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v13 v15 v16 v21 v22 v23 v25
du_byE_2154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
du_byE_2154 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = case coe v17 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
        -> if coe v18
             then coe
                    seq (coe v19)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_is'45'just_20
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeStepPick.du_pickStep_4372
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v0)
                          (coe
                             MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                             (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                          (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3))
                          (coe MAlonzo.Code.Once.LinCore.Machine.Literals.du_wordOf_860)
                          (coe MAlonzo.Code.Once.LinCore.Machine.Literals.du_ldConst_856)
                          (coe (\ v20 -> 0 :: Integer))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v9)
                          (coe v11) (coe v8)
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.du_foldI'45'lent_1954
                             (coe
                                MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                             (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                             (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v5)
                             (coe v7) (coe v8) (coe v9) (coe v6) (coe v10) (coe v11) (coe v12)
                             (coe v13))
                          (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                          (coe MAlonzo.Code.Once.LinCore.Lower.du_nameR_816 v4)
                          (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                          (coe v15) (coe v16)
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe du_zS_2126 (coe v14))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                          (coe
                             MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.du_nodesOf_2926
                             (coe
                                MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Recursion.C_pick_862)
                             (coe du_cS_2128 (coe v14)))
                          (coe d_oVD_1904 v0 v1 v2 v3) (coe du_cS_2128 (coe v14))))
             else coe seq (coe v19) (coe v18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.zS
d_zS_2176 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_zS_2176 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_zS_2176 v21
du_zS_2176 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_zS_2176 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_zS_3056
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.cS
d_cS_2178 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
d_cS_2178 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_cS_2178 v21
du_cS_2178 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774
du_cS_2178 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_cS_3078
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tp
d_tp_2180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
d_tp_2180 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_tp_2180 v21
du_tp_2180 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer
du_tp_2180 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tp_3082
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.tqs
d_tqs_2182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
d_tqs_2182 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_tqs_2182 v21
du_tqs_2182 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer]
du_tqs_2182 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.d_tqs_3084
      (coe v0)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._.byK
d_byK_2186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_byK_2186 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 v13 ~v14 v15
           v16 ~v17 ~v18 ~v19 ~v20 v21 v22 ~v23
  = du_byK_2186
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v13 v15 v16 v21 v22
du_byK_2186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  [Integer] -> Bool
du_byK_2186 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = let v16 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v15 of
         (:) v17 v18
           -> case coe v18 of
                (:) v19 v20
                  -> case coe v20 of
                       []
                         -> coe
                              MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Expr.du_plainE_2876
                                 (coe du_zS_2176 (coe v14)))
                              (coe
                                 du_byE_2198 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                                 (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                                 (coe v13) (coe v14) (coe v17) (coe v19)
                                 (coe
                                    MAlonzo.Code.Data.List.Properties.du_'8801''45'dec_60
                                    (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                       (coe du_tp_2180 (coe v14))
                                       (coe
                                          MAlonzo.Code.Data.List.Base.du_reverse_444
                                          (coe du_tqs_2182 (coe v14))))
                                    (coe v15)))
                       _ -> coe v16
                _ -> coe v16
         _ -> coe v16)
-- Once.LinCore.VCode.Passes.NodeDecided._._._._._._._.byE
d_byE_2198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
d_byE_2198 v0 v1 v2 v3 v4 v5 v6 v7 v8 ~v9 v10 v11 ~v12 v13 ~v14 v15
           v16 ~v17 ~v18 ~v19 ~v20 v21 v22 v23 ~v24 v25
  = du_byE_2198
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v13 v15 v16 v21 v22 v23 v25
du_byE_2198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.CoreRun.T_Flat_1280 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Normalise.T_SV_774 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Form.T_ShapeT_2960 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Bool
du_byE_2198 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17
  = case coe v17 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v18 v19
        -> if coe v18
             then coe
                    seq (coe v19)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeStep.du_facts'63'_4050
                       (coe
                          MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                       (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8)
                       (coe
                          MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
                          (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                          (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))
                       (coe d_NCTY_1898 (coe v0) (coe v1) (coe v2) (coe v3)) (coe v9)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.NodeVal.du_foldI'45'lent_1954
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                          (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_230 (coe v0))
                          (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v5)
                          (coe v7) (coe v8) (coe v9) (coe v6) (coe v10) (coe v11) (coe v12)
                          (coe v13))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                       (coe MAlonzo.Code.Once.LinCore.Lower.du_nameR_816 v4)
                       (coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v8))
                       (coe v15) (coe v16)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe du_zS_2176 (coe v14))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe du_cS_2178 (coe v14))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             else coe seq (coe v19) (coe v18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._.lentK
d_lentK_2228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
d_lentK_2228 v0 ~v1 ~v2 ~v3 v4 v5 = du_lentK_2228 v0 v4 v5
du_lentK_2228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 -> Bool
du_lentK_2228 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v4 v5 v6 v11
           -> case coe v1 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v12 v13 v14
                  -> case coe v12 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v15
                         -> case coe v15 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v16 v17
                                -> case coe v16 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v18
                                       -> coe
                                            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_recOn_2702
                                            (coe
                                               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234
                                               (coe v0))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042
                                               (coe v12)
                                               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                                               (coe v14))
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104
                                               v4 v5 v6 v11)
                                     _ -> coe v3
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.LinCore.VCode.Passes.NodeDecided._.go
d_go_2234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> Bool
d_go_2234 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v6 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       d_keyOK_1910 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v8)
                       (coe v9))
                    (coe
                       d_go_2234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
                       (coe addInt (coe (1 :: Integer)) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.NodeDecided._.nodesOK?
d_nodesOK'63'_2246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_nodesOK'63'_2246 v0 v1 v2 v3
  = coe
      d_go_2234 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Passes.NodeDecided._.lentRec?
d_lentRec'63'_2248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Bool
d_lentRec'63'_2248 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14
      (coe
         (\ v4 ->
            coe
              du_lentK_2228 (coe v0)
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v4))
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v4))))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_bw_8) (coe v1)
            (coe v2) (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
