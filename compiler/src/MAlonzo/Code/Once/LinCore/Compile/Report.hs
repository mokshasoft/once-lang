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

module MAlonzo.Code.Once.LinCore.Compile.Report where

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
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Store
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Compile.Report._.Key
d_Key_18 a0 a1 a2 = ()
-- Once.LinCore.Compile.Report._.AKey
d_AKey_60 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_AKey_60 = erased
-- Once.LinCore.Compile.Report._.Univ
d_Univ_62 a0 a1 = ()
-- Once.LinCore.Compile.Report._.Univ.cts
d_cts_70 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_70 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_3144 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.cts⊆
d_cts'8838'_72 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_72 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_3148 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.keys
d_keys_74 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_74 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_3134 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.lct
d_lct_76 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_76 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_3154 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.nus
d_nus_78 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_78 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_3138 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.obs
d_obs_80 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_80 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_3140 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.ops
d_ops_82 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_82 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_3142 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.tys
d_tys_84 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_84 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_3136 (coe v0)
-- Once.LinCore.Compile.Report._.Univ.tys-cl
d_tys'45'cl_86 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_86 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_3152 (coe v0)
-- Once.LinCore.Compile.Report._.Verdict
d_Verdict_94 a0 a1 = ()
-- Once.LinCore.Compile.Report.Own
d_Own_108 a0 a1 = ()
data T_Own_108 = C_owned_110 | C_borrowed_112
-- Once.LinCore.Compile.Report.Line
d_Line_114 a0 a1 = ()
data T_Line_114
  = C_line_132 MAlonzo.Code.Once.SourcePath.T_SrcPath_60 T_Own_108
               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
               Bool
-- Once.LinCore.Compile.Report.Line.path
d_path_124 ::
  T_Line_114 -> MAlonzo.Code.Once.SourcePath.T_SrcPath_60
d_path_124 v0
  = case coe v0 of
      C_line_132 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.Line.own
d_own_126 :: T_Line_114 -> T_Own_108
d_own_126 v0
  = case coe v0 of
      C_line_132 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.Line.verdict
d_verdict_128 ::
  T_Line_114 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854
d_verdict_128 v0
  = case coe v0 of
      C_line_132 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.Line.looped
d_looped_130 :: T_Line_114 -> Bool
d_looped_130 v0
  = case coe v0 of
      C_line_132 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.placeOf
d_placeOf_136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_placeOf_136 ~v0 ~v1 v2 v3 = du_placeOf_136 v2 v3
du_placeOf_136 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_placeOf_136 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v3 v4 v5 v9
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v10 v11 v12
                  -> case coe v10 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                         -> case coe v11 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v14
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                        (coe C_owned_110))
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.LinCore.Image.Machine.C_kbfold_1104 v3 v4 v5 v10
           -> case coe v0 of
                MAlonzo.Code.Once.LinCore.Image.Machine.C_bsig_1042 v11 v12 v13
                  -> case coe v11 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v14
                         -> case coe v14 of
                              MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v15 v16
                                -> case coe v15 of
                                     MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v17
                                       -> coe
                                            MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                               (coe C_borrowed_112))
                                     _ -> coe v2
                              _ -> coe v2
                       _ -> coe v2
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v2)
-- Once.LinCore.Compile.Report.lineOf
d_lineOf_142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool -> Maybe T_Line_114
d_lineOf_142 ~v0 ~v1 v2 v3 v4 = du_lineOf_142 v2 v3 v4
du_lineOf_142 ::
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool -> Maybe T_Line_114
du_lineOf_142 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
           -> case coe v4 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                  -> case coe v1 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                         -> coe
                              MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                              (coe C_line_132 (coe v5) (coe v6) (coe v7) (coe v2))
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v3)
-- Once.LinCore.Compile.Report.foldLine
d_foldLine_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool -> Maybe T_Line_114
d_foldLine_154 v0 ~v1 v2 v3 = du_foldLine_154 v0 v2 v3
du_foldLine_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool -> Maybe T_Line_114
du_foldLine_154 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> coe
             du_lineOf_142 (coe du_placeOf_136 (coe v3) (coe v4))
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_verdictOf_2580
                (coe v0) (coe v3) (coe v4))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.consM
d_consM_160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Maybe T_Line_114 -> [T_Line_114] -> [T_Line_114]
d_consM_160 ~v0 ~v1 v2 v3 = du_consM_160 v2 v3
du_consM_160 :: Maybe T_Line_114 -> [T_Line_114] -> [T_Line_114]
du_consM_160 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.linesOf
d_linesOf_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Bool] -> [T_Line_114]
d_linesOf_168 v0 ~v1 v2 v3 = du_linesOf_168 v0 v2 v3
du_linesOf_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Bool] -> [T_Line_114]
du_linesOf_168 v0 v1 v2
  = case coe v1 of
      [] -> coe v1
      (:) v3 v4
        -> case coe v2 of
             []
               -> coe
                    du_consM_160
                    (coe
                       du_foldLine_154 (coe v0) (coe v3)
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
                    (coe du_linesOf_168 (coe v0) (coe v4) (coe v2))
             (:) v5 v6
               -> coe
                    du_consM_160 (coe du_foldLine_154 (coe v0) (coe v3) (coe v5))
                    (coe du_linesOf_168 (coe v0) (coe v4) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.foldLines
d_foldLines_184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [Bool] -> [T_Line_114]
d_foldLines_184 v0 ~v1 v2 v3 = du_foldLines_184 v0 v2 v3
du_foldLines_184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [Bool] -> [T_Line_114]
du_foldLines_184 v0 v1 v2
  = coe
      du_linesOf_168 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432 (coe v1))
      (coe v2)
-- Once.LinCore.Compile.Report.showOwn
d_showOwn_220 ::
  T_Own_108 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showOwn_220 v0
  = case coe v0 of
      C_owned_110 -> coe ("owned" :: Data.Text.Text)
      C_borrowed_112 -> coe ("borrowed" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.showLoop
d_showLoop_222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showLoop_222 ~v0 ~v1 v2 v3 = du_showLoop_222 v2 v3
du_showLoop_222 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.T_Verdict_854 ->
  Bool -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showLoop_222 v0 v1
  = let v2 = "" :: Data.Text.Text in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.C_general_858 v3
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                  -> coe (", in a loop" :: Data.Text.Text)
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.Compile.Report.showLine
d_showLine_230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  T_Line_114 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showLine_230 ~v0 ~v1 v2 = du_showLine_230 v2
du_showLine_230 ::
  T_Line_114 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showLine_230 v0
  = case coe v0 of
      C_line_132 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("fold " :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (MAlonzo.Code.Once.SourcePath.d_showPath_84 (coe v1))
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (d_showOwn_220 (coe v2))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" " :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Verdict.du_showVerdict_1100
                               (coe v3))
                            (coe du_showLoop_222 (coe v3) (coe v4)))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.insertS
d_insertS_240 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_insertS_240 ~v0 ~v1 v2 v3 = du_insertS_240 v2 v3
du_insertS_240 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_insertS_240 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.String.Properties.d__'61''61'__86 (coe v0)
                (coe v2))
             (coe v1)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe
                   MAlonzo.Code.Relation.Nullary.Decidable.Core.du_isYes_132
                   (coe
                      MAlonzo.Code.Data.String.Properties.d__'60''63'__64 (coe v0)
                      (coe v2)))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                   (coe du_insertS_240 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.sortUniq
d_sortUniq_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
d_sortUniq_250 ~v0 ~v1 v2 = du_sortUniq_250 v2
du_sortUniq_250 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6]
du_sortUniq_250 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe du_insertS_240 (coe v1) (coe du_sortUniq_250 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Compile.Report.reportText
d_reportText_256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [Bool] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_reportText_256 v0 ~v1 v2 v3 = du_reportText_256 v0 v2 v3
du_reportText_256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [Bool] -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_reportText_256 v0 v1 v2
  = coe
      MAlonzo.Code.Data.String.Base.d_concat_28
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe ("# once --report 1\n" :: Data.Text.Text))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v3 ->
                  coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20 v3
                    ("\n" :: Data.Text.Text)))
            (coe
               du_sortUniq_250
               (coe
                  MAlonzo.Code.Data.List.Base.du_map_22 (coe du_showLine_230)
                  (coe du_foldLines_184 (coe v0) (coe v1) (coe v2))))))
