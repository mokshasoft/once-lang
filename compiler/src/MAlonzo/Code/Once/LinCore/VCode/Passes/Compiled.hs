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

module MAlonzo.Code.Once.LinCore.VCode.Passes.Compiled where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Compile.ImageAndFile
import qualified MAlonzo.Code.Once.LinCore.Compile.Loader
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Program
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.CallRoom
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.BoundsChosen
import qualified MAlonzo.Code.Once.LinCore.VCode.Passes.AccId
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Passes.Compiled._.VFun
d_VFun_14 a0 a1 = ()
-- Once.LinCore.VCode.Passes.Compiled._.VFun.arms
d_arms_20 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_20 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.VFun.blocks
d_blocks_22 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_22 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.VFun.entry
d_entry_24 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_24 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.VFun.frame
d_frame_26 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_26 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.VFun.name
d_name_28 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_28 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.VFun.params
d_params_30 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_30 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.VFun.retw
d_retw_32 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_32 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled.Compiled
d_Compiled_40 a0 a1 a2 a3 = ()
data T_Compiled_40
  = C_compiled'45'of_72 MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
                        [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
                        (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) Integer
                        (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer)
-- Once.LinCore.VCode.Passes.Compiled.Compiled.mainF
d_mainF_60 ::
  T_Compiled_40 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mainF_60 v0
  = case coe v0 of
      C_compiled'45'of_72 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Compiled.Compiled.VP
d_VP_62 ::
  T_Compiled_40 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_VP_62 v0
  = case coe v0 of
      C_compiled'45'of_72 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Compiled.Compiled.free
d_free_64 ::
  T_Compiled_40 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_free_64 v0
  = case coe v0 of
      C_compiled'45'of_72 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Compiled.Compiled.N
d_N_66 :: T_Compiled_40 -> Integer
d_N_66 v0
  = case coe v0 of
      C_compiled'45'of_72 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Compiled.Compiled.H
d_H_68 ::
  T_Compiled_40 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_H_68 v0
  = case coe v0 of
      C_compiled'45'of_72 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Passes.Compiled.Compiled.imageR
d_imageR_70 ::
  T_Compiled_40 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_imageR_70 = erased
-- Once.LinCore.VCode.Passes.Compiled._._.H
d_H_88 ::
  T_Compiled_40 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_H_88 v0 = coe d_H_68 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._._.N
d_N_90 :: T_Compiled_40 -> Integer
d_N_90 v0 = coe d_N_66 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._._.VP
d_VP_92 ::
  T_Compiled_40 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_VP_92 v0 = coe d_VP_62 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._._.free
d_free_94 ::
  T_Compiled_40 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_free_94 v0 = coe d_free_64 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._._.imageR
d_imageR_96 ::
  T_Compiled_40 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_imageR_96 = erased
-- Once.LinCore.VCode.Passes.Compiled._._.mainF
d_mainF_98 ::
  T_Compiled_40 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_mainF_98 v0 = coe d_mainF_60 (coe v0)
-- Once.LinCore.VCode.Passes.Compiled._.Covered
d_Covered_100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Compiled_40 -> ()
d_Covered_100 = erased
-- Once.LinCore.VCode.Passes.Compiled._.covered?
d_covered'63'_102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Compiled_40 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_covered'63'_102 v0 v1 v2 ~v3 v4 = du_covered'63'_102 v0 v1 v2 v4
du_covered'63'_102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  T_Compiled_40 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_covered'63'_102 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_progOK'63'_1230
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
      (coe v1) (coe v2) (coe d_H_68 (coe v3)) (coe d_free_64 (coe v3))
      (coe d_N_66 (coe v3)) (coe d_mainF_60 (coe v3))
      (coe d_VP_62 (coe v3))
      (coe MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_cv'8320'_706)
-- Once.LinCore.VCode.Passes.Compiled._.PushCovered
d_PushCovered_104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Compiled_40 -> ()
d_PushCovered_104 = erased
-- Once.LinCore.VCode.Passes.Compiled._.pushCovered?
d_pushCovered'63'_106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Compiled_40 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_pushCovered'63'_106 v0 v1 v2 ~v3 v4
  = du_pushCovered'63'_106 v0 v1 v2 v4
du_pushCovered'63'_106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  T_Compiled_40 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_pushCovered'63'_106 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_progOK'63'_1230
      (coe
         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
      (coe v1) (coe v2) (coe d_H_68 (coe v3)) (coe d_free_64 (coe v3))
      (coe d_N_66 (coe v3)) (coe d_mainF_60 (coe v3))
      (coe d_VP_62 (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_cvP_710
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe v0)
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
         (coe v1) (coe v2) (coe d_H_68 (coe v3)) (coe d_free_64 (coe v3)))
-- Once.LinCore.VCode.Passes.Compiled._.widen
d_widen_108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Compiled_40 ->
  MAlonzo.Code.Once.LinCore.VCode.Check.Program.T_ProgOK_762 ->
  MAlonzo.Code.Once.LinCore.VCode.Check.Program.T_ProgOK_762
d_widen_108 ~v0 ~v1 ~v2 ~v3 v4 = du_widen_108 v4
du_widen_108 ::
  T_Compiled_40 ->
  MAlonzo.Code.Once.LinCore.VCode.Check.Program.T_ProgOK_762 ->
  MAlonzo.Code.Once.LinCore.VCode.Check.Program.T_ProgOK_762
du_widen_108 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Program.du_widen_1010
      (coe d_VP_62 (coe v0))
-- Once.LinCore.VCode.Passes.Compiled.searched
d_searched_122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_Compiled_40
d_searched_122 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_compiled'45'of_72 v5 v6 v3 v4
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Emit.BoundsChosen.d_chosen_190
            (coe
               MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
            (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
            (coe v1) (coe v2) (coe v3) (coe v5) (coe v6)))
-- Once.LinCore.VCode.Passes.Compiled.handed
d_handed_154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
   [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> AgdaAny) ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_handed_154 ~v0 ~v1 v2 ~v3 v4 v5 v6 = du_handed_154 v2 v4 v5 v6
du_handed_154 ::
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
   [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]) ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_handed_154 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_passB_62 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32) (coe v1) (coe v2)
         (coe v3))
      erased
-- Once.LinCore.VCode.Passes.Compiled.passed
d_passed_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  ([MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
   [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
   [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]) ->
  Integer ->
  [[MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_Compiled_40
d_passed_184 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_searched_122 (coe v0) (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.d_freeSet_332
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe du_handed_154 (coe v3) (coe v5) (coe v6) (coe v7))))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
               (coe du_handed_154 (coe v3) (coe v5) (coe v6) (coe v7)))))
      (coe v4)
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_handed_154 (coe v3) (coe v5) (coe v6) (coe v7))))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
            (coe du_handed_154 (coe v3) (coe v5) (coe v6) (coe v7))))
-- Once.LinCore.VCode.Passes.Compiled.compiled
d_compiled_218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 -> T_Compiled_40
d_compiled_218 v0 v1 v2 v3 v4 v5
  = coe
      d_passed_184 (coe v0) (coe v4) (coe v5)
      (coe
         (\ v6 v7 ->
            coe
              MAlonzo.Code.Data.List.Base.du_map_22
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.CallRoom.d_roomFn_932
                 (coe
                    MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
                 (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
                 (coe v4) (coe v5))
              (coe
                 MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_pickLoops_3138
                 (coe v6) (coe v7))))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe du_n_232 (coe v0) (coe v1) (coe v2) (coe v3)))
         (coe du_n_232 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops'8347'_15292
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
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.CallRoom.d_roomFn_932
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_234 (coe v0))
         (coe MAlonzo.Code.Once.LinCore.Compile.Loader.d_ldConst_12)
         (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_mainV'8347'_15290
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
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3))))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vprog'8347'_15288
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
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
-- Once.LinCore.VCode.Passes.Compiled._.n
d_n_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 -> Integer
d_n_232 v0 v1 v2 v3 ~v4 ~v5 = du_n_232 v0 v1 v2 v3
du_n_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 -> Integer
du_n_232 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_length_268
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
-- Once.LinCore.VCode.Passes.Compiled.NoPass
d_NoPass_244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 -> ()
d_NoPass_244 = erased
-- Once.LinCore.VCode.Passes.Compiled.noPass?
d_noPass'63'_264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_noPass'63'_264 v0 v1 v2 v3 ~v4 ~v5
  = du_noPass'63'_264 v0 v1 v2 v3
du_noPass'63'_264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
du_noPass'63'_264 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Passes.AccId.du_noForms'63'_54
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_vloops'8347'_15292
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
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v3)))
-- Once.LinCore.VCode.Passes.Compiled.compiled-VP
d_compiled'45'VP_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compiled'45'VP_286 = erased
-- Once.LinCore.VCode.Passes.Compiled.compiled-main
d_compiled'45'main_306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compiled'45'main_306 = erased
-- Once.LinCore.VCode.Passes.Compiled.compiled-vp-eq
d_compiled'45'vp'45'eq_326 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compiled'45'vp'45'eq_326 = erased
-- Once.LinCore.VCode.Passes.Compiled.compiled-main-eq
d_compiled'45'main'45'eq_348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compiled'45'main'45'eq_348 = erased
-- Once.LinCore.VCode.Passes.Compiled.prog-vp
d_prog'45'vp_374 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_prog'45'vp_374 = erased
